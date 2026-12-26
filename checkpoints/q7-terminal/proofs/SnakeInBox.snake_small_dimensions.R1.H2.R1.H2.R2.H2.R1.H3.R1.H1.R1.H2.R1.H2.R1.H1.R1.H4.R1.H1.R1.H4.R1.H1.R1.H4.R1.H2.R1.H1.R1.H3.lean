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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4588025) (leaf 4522433))) (.fork (leaf 4489617) (.fork (leaf 39729766433) (leaf 138003676356763)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 466329117457) (leaf 85214231748627))) (.fork (.fork (leaf 16084282273381965851) (leaf 128108474212521)) (.fork (leaf 56007327) (leaf 136902151184565))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (.fork (leaf 44562194537) (leaf 68723570810925))) (.fork (.fork (leaf 56628540203047) (leaf 57842559)) (.fork (leaf 130303738880045) (leaf 141304224768221)))) (.fork (.fork (leaf 62129454243881) (.fork (leaf 52615184480) (leaf 55597677))) (.fork (.fork (leaf 42548682827) (leaf 130306960629837)) (.fork (leaf 1228109365533442170262822191216) (leaf 97318524526761))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(monoC true 28 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(monoC true 16 5 (by decide))⟩⟩,⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136903762043033) (.fork (leaf 16404059292234702979) (leaf 86322065858587))) (.fork (.fork (leaf 4456847) (leaf 54516201)) (.fork (leaf 72018749857795) (leaf 138005018271867)))) (.fork (.fork (leaf 130303738617901) (.fork (leaf 125908377247941) (leaf 65427854876711))) (.fork (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676)) (.fork (leaf 4473269) (leaf 41206341687))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(monoC true 10 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 26 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 434381398715) (.fork (leaf 4292977) (leaf 141304358904001))) (.fork (.fork (leaf 4522455) (leaf 59930162339885)) (.fork (leaf 141303956250857) (leaf 1010224360840220446634527490072)))) (.fork (.fork (leaf 56318661) (.fork (leaf 103915996946589) (leaf 113811198713999))) (.fork (.fork (leaf 124806583574659) (leaf 475457037097)) (.fork (leaf 66528037642281) (leaf 54225993848))))) :=
  ⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 20 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (missingC h 59 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 135804115935383) (.fork (leaf 55794309) (leaf 43433863667727))) (.fork (leaf 4407735) (.fork (leaf 43219853397) (leaf 4489677)))) (.fork (.fork (leaf 138005018599635) (.fork (leaf 106113677893777) (leaf 1074605100974805312646807699506))) (.fork (.fork (leaf 38118957065) (leaf 4473219)) (.fork (leaf 34636831121435) (leaf 4538825))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 120409073868827) (.fork (leaf 56728311) (leaf 4399639))) (.fork (.fork (leaf 125909316427875) (leaf 54860307)) (.fork (leaf 95119231787051) (leaf 58384713)))) (.fork (.fork (leaf 139105066770555) (.fork (leaf 4407763) (leaf 124807926014083))) (.fork (.fork (leaf 85222285795459) (leaf 452503003883)) (.fork (leaf 99516876496949) (leaf 601))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),⟨(monoC true 22 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(endC h 35 true (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (.fork (leaf 4489629) (leaf 467537224469))) (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 67627146567755)) (.fork (leaf 460020114175) (leaf 673)))) (.fork (.fork (leaf 54139323) (.fork (leaf 1143928535577249675705230409806) (leaf 140204444672183))) (.fork (.fork (leaf 4506029) (leaf 4538837)) (.fork (leaf 1005271996146404660473263865878) (leaf 455724622579))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(incC true 24 49 7 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel))⟩,⟨(incC true 19 38 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 8 4 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(incC true 16 32 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 25840603766799) (.fork (leaf 42817151055) (leaf 53598585))) (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 470893077275)) (.fork (leaf 132503030833321) (leaf 67626072629275)))) (.fork (.fork (leaf 4424193) (.fork (leaf 136903762026649) (leaf 107213323526147))) (.fork (.fork (leaf 69826438094895) (leaf 4243787)) (.fork (leaf 141304358510783) (leaf 4563499))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(monoC true 5 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54696447) (.fork (leaf 132505178579145) (leaf 4358521))) (.fork (leaf 58384681) (.fork (leaf 4489723) (leaf 4374829)))) (.fork (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 4325757) (leaf 51809779796))) (.fork (.fork (leaf 4588005) (leaf 55450203)) (.fork (leaf 435992208065) (leaf 114912723574861))))) :=
  ⟨⟨⟨(monoC true 11 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨(endC h 19 true (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (missingC h 41 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩,⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57285435) (.fork (leaf 141304224686273) (leaf 62125695672337))) (.fork (.fork (leaf 62129454063689) (leaf 4456857)) (.fork (leaf 56367819) (leaf 106115691307167)))) (.fork (.fork (leaf 124801751244899) (.fork (leaf 4587983) (leaf 62127843418129))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 476933612333)) (.fork (leaf 118211661586583) (leaf 15976165094388424707))))) :=
  ⟨⟨⟨(monoC true 25 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(incC true 30 61 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106115288719541) (.fork (leaf 43756789853) (leaf 94018647187587))) (.fork (.fork (leaf 53926305) (leaf 139104664330421)) (.fork (leaf 4571523) (leaf 52228882915343)))) (.fork (.fork (leaf 48453926946) (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 450892194535) (leaf 4374827)) (.fork (leaf 4571561) (leaf 139105067229307))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (.fork (leaf 4571585) (leaf 49796268086))) (.fork (.fork (leaf 4538769) (leaf 40132468775)) (.fork (leaf 138003407790235) (leaf 112706183635021)))) (.fork (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 136905372803241) (leaf 136901614280873))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 44964896879)) (.fork (leaf 44535523156041) (leaf 4588021))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 18 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 54 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440533) (.fork (leaf 66527500754985) (leaf 55614063))) (.fork (leaf 42682916941) (.fork (leaf 53565813) (leaf 1138976170883397857448144502860)))) (.fork (.fork (leaf 57465681) (.fork (leaf 132503030849709) (leaf 67626206978075))) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 107211712913411)) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(monoC true 16 6 (by decide))⟩⟩,⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 26 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 130307497500845) (.fork (leaf 120407060602907) (leaf 56548065))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 54663675)) (.fork (leaf 732911281978543932467369525284) (leaf 4276601)))) (.fork (.fork (leaf 1044890912811712427400822308902) (.fork (leaf 72022507954179) (leaf 1252872095844639916863203786938))) (.fork (.fork (leaf 4243837) (leaf 51407077454)) (.fork (leaf 453979579121) (leaf 42334217707533))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(monoC true 21 8 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(monoC true 11 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 38 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4571573) (.fork (leaf 623) (leaf 53205321))) (.fork (.fork (leaf 4358513) (leaf 1064685864255900868649226977326)) (.fork (leaf 62125695672361) (leaf 4473321)))) (.fork (.fork (leaf 1010214688548219814063071363096) (.fork (leaf 461496689413) (leaf 106115691372719))) (.fork (.fork (leaf 42686259806) (leaf 444985893593)) (.fork (leaf 44535388905489) (leaf 100617059377319))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(monoC true 3 2 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(incC true 9 19 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58203051) (.fork (leaf 141304358985951) (leaf 457201197817))) (.fork (.fork (leaf 4522423) (leaf 647)) (.fork (leaf 4587981) (leaf 136905641205941)))) (.fork (.fork (leaf 106113677861009) (.fork (leaf 57662313) (leaf 4473267))) (.fork (.fork (leaf 575) (leaf 4530727)) (.fork (leaf 140203907735727) (leaf 464852542219))))) :=
  ⟨⟨⟨(monoC true 30 10 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(incC true 17 35 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54430859288579) (.fork (leaf 127008828317795) (leaf 990414902064898750246514917392))) (.fork (leaf 137997233119323) (.fork (leaf 1049843277800734667185862017064) (leaf 4555179)))) (.fork (.fork (leaf 140204578660475) (.fork (leaf 95115071037453) (leaf 117111747322053))) (.fork (.fork (leaf 61029808365639) (leaf 50601672770)) (.fork (leaf 99516339658901) (leaf 1079557465668652625655670014100))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53332689936415) (.fork (leaf 4972718) (leaf 53008689))) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4571549)) (.fork (leaf 57105189) (leaf 68727060930605)))) (.fork (.fork (leaf 15940171481205268579) (.fork (leaf 56187573) (leaf 138001260109979))) (.fork (.fork (leaf 4325729) (leaf 45636067449)) (.fork (leaf 69823216672815) (leaf 443643552467))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(monoC true 2 1 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 59 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(incC true 8 16 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 124805644050563) (leaf 58022805))) (.fork (.fork (leaf 53332690018391) (leaf 4211071)) (.fork (leaf 53823291506) (leaf 641)))) (.fork (.fork (leaf 128106594902153) (.fork (leaf 69827109511271) (leaf 4588017))) (.fork (.fork (leaf 88521223381137) (leaf 57613155)) (.fork (leaf 22541129293829) (leaf 132503030833297))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 10 (by decide))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(monoC true 27 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522497) (.fork (leaf 4432411) (leaf 4456905))) (.fork (.fork (leaf 464449839883) (leaf 4522431)) (.fork (leaf 129207986053219) (leaf 448207512287)))) (.fork (.fork (leaf 137997098901619) (.fork (leaf 4588027) (leaf 1158785629363652716749034520660))) (.fork (.fork (leaf 52212482138) (leaf 56630687948871)) (.fork (leaf 110511187435657) (leaf 437334549187))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(incC true 11 22 6 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(incC true 4 8 2 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 121509793800269) (.fork (leaf 68727597867061) (leaf 141303956250817))) (.fork (leaf 69826572574823) (.fork (leaf 16516663028424859803) (leaf 4260169)))) (.fork (.fork (leaf 138004481728715) (.fork (leaf 124801482776611) (leaf 62127843385361))) (.fork (.fork (leaf 58399683) (leaf 96218744217647)) (.fork (leaf 747768376060085868192602570766) (leaf 132506789388457))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136901614297269) (.fork (leaf 655) (leaf 112711552868493))) (.fork (.fork (leaf 53959077) (leaf 4211023)) (.fork (leaf 473577759523) (leaf 583)))) (.fork (.fork (leaf 4538827) (.fork (leaf 88521223397517) (leaf 56908557))) (.fork (.fork (leaf 4424129) (leaf 48856629288)) (.fork (leaf 133605897822307) (leaf 55073325))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 19 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 4497955) (leaf 4424105))) (.fork (.fork (leaf 58384761) (leaf 4555177)) (.fork (leaf 140204713140347) (leaf 4243835)))) (.fork (.fork (leaf 4555201) (.fork (leaf 4506001) (leaf 57729259741193))) (.fork (.fork (leaf 101716973494325) (leaf 593)) (.fork (leaf 138003407855771) (leaf 121506572230797))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 105015105871919) (.fork (leaf 4432411) (leaf 85214231748619))) (.fork (.fork (leaf 16079778123998781467) (leaf 136905372803273)) (.fork (leaf 101716973658265) (leaf 871577492225609516479488393248)))) (.fork (.fork (leaf 665) (.fork (leaf 473846227747) (leaf 72022508199939))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4424149)) (.fork (leaf 69827243729007) (leaf 66527500755017))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [17, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 52883652708) (.fork (leaf 455456154355) (leaf 635))) (.fork (leaf 437603017411) (.fork (leaf 68727329169461) (leaf 57449295)))) (.fork (.fork (leaf 106114751783085) (.fork (leaf 80823433846787) (leaf 69826572574767))) (.fork (.fork (leaf 132507057627309) (leaf 86322065793051)) (.fork (leaf 56531679) (leaf 72019286728707))))) :=
  ⟨⟨⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),⟨(incC true 16 32 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(incC true 4 8 4 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(monoC true 26 8 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138004481663099) (.fork (leaf 940910596906454227163330347068) (leaf 55401045))) (.fork (.fork (leaf 24740152582149) (leaf 4522421)) (.fork (leaf 615) (leaf 139103053652125)))) (.fork (.fork (leaf 4309361) (.fork (leaf 68726792233005) (leaf 16516627844052246619))) (.fork (.fork (leaf 139100905971885) (leaf 124801482793059)) (.fork (leaf 5014110) (leaf 54303183))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(monoC true 15 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407759) (.fork (leaf 53331750395977) (leaf 99517413531813))) (.fork (.fork (leaf 58186665) (leaf 105015105904807)) (.fork (leaf 141304358985975) (leaf 4325759)))) (.fork (.fork (leaf 62129453998121) (.fork (leaf 54494462076) (leaf 4407703))) (.fork (.fork (leaf 457066963705) (leaf 4456887)) (.fork (leaf 645) (leaf 53778831))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 17 35 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 29140078370853) (.fork (leaf 4506061) (leaf 66528440279095))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 138005018599603)) (.fork (leaf 57645927) (leaf 40134925950981)))) (.fork (.fork (leaf 68725718556749) (.fork (leaf 569) (leaf 52229017165851))) (.fork (.fork (leaf 464718308107) (leaf 54876693)) (.fork (leaf 132505178546321) (leaf 137997233119347))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 8 (by decide +kernel)),(monoC true 12 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384717) (.fork (leaf 140204578857083) (leaf 124808194449539))) (.fork (.fork (leaf 98416693764227) (leaf 55253571)) (.fork (leaf 53332690001951) (leaf 40669405231)))) (.fork (.fork (leaf 52822711) (.fork (leaf 911196408632676376074215096368) (leaf 4522397))) (.fork (.fork (leaf 57088803) (leaf 105015105675311)) (.fork (leaf 67627146567723) (leaf 16408510665058967587))))) :=
  ⟨⟨⟨(endC h 37 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel)),(carry (bothC h 22 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 1 2 1 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56171187) (.fork (leaf 45501833335) (leaf 443509318355))) (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 53331750412361)) (.fork (leaf 58006419) (leaf 4555181)))) (.fork (.fork (leaf 4587989) (.fork (leaf 43432789811215) (leaf 1084509830362490931464203714614))) (.fork (.fork (leaf 53332690018385) (leaf 639)) (.fork (leaf 1138976170883411369896697167948) (leaf 4530727))))) :=
  ⟨⟨⟨(monoC true 19 7 (by decide)),⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(incC true 8 16 4 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106114751766673) (.fork (leaf 53332555767885) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 136904835801289) (leaf 16480616639220310139)) (.fork (leaf 46843117578) (leaf 448073278175)))) (.fork (.fork (leaf 4276521) (.fork (leaf 114912724066449) (leaf 141303956283625))) (.fork (.fork (leaf 130304007577645) (leaf 4522491)) (.fork (leaf 1158785629363639204299945443412) (leaf 51944013910))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(incC true 11 22 5 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 454248047345) (.fork (leaf 130306960629957) (leaf 822024830477183337389646970892))) (.fork (.fork (leaf 4456879) (leaf 138004616012003)) (.fork (leaf 4473241) (leaf 461765157637)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 124802288115811) (leaf 985462536780692576485103419406))) (.fork (.fork (leaf 114912858317001) (leaf 931005867666333555936184696888)) (.fork (leaf 62128917192777) (leaf 58383297))))) :=
  ⟨⟨⟨(incC true 15 31 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(incC true 20 41 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel)),(monoC true 31 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 15971660945005240323) (.fork (leaf 55958169) (leaf 101717107974313))) (.fork (leaf 653) (.fork (leaf 4456927) (leaf 111610833232003)))) (.fork (.fork (leaf 53942691) (.fork (leaf 56628003282983) (leaf 134705544077493))) (.fork (.fork (leaf 653673446877058986333161201670) (leaf 4596271)) (.fork (leaf 52231030431771) (leaf 56892171))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel)),⟨(monoC true 18 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 7 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel)),(monoC true 23 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42336097181701) (.fork (leaf 129207851311203) (leaf 55056939))) (.fork (.fork (leaf 137996964552795) (leaf 4456953)) (.fork (leaf 1049843277800734667185996464168) (leaf 1054795642494563965795006758954)))) (.fork (.fork (leaf 139105067163771) (.fork (leaf 95115071070253) (leaf 4596271))) (.fork (.fork (leaf 61029942616163) (leaf 4571537)) (.fork (leaf 452368769771) (leaf 599))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 4 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (.fork (leaf 4424093) (leaf 96218475782191))) (.fork (.fork (leaf 53332287332425) (leaf 4210991)) (.fork (leaf 85218258313243) (leaf 132506789159081)))) (.fork (.fork (leaf 56138415) (.fork (leaf 136901614280857) (leaf 871577492225609516479488393296))) (.fork (.fork (leaf 671) (leaf 54122937)) (.fork (leaf 53331750412365) (leaf 473980461859))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 19 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(monoC true 8 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440493) (.fork (leaf 139105067180253) (leaf 4473301))) (.fork (.fork (leaf 118211393167559) (leaf 57731273269289)) (.fork (leaf 455590388467) (leaf 5218380)))) (.fork (.fork (leaf 53582199) (.fork (leaf 1138976170883411369896696709196) (leaf 4456945))) (.fork (.fork (leaf 470758843163) (leaf 106114751766697)) (.fork (leaf 89620063739907) (leaf 1129071441495734758279361364040))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 6 (by decide +kernel)),(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 5 3 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69826438291503) (.fork (leaf 16476099295160590435) (leaf 139104127393965))) (.fork (leaf 125909315919971) (.fork (leaf 54680061) (leaf 132505178595473)))) (.fork (.fork (leaf 4301323) (.fork (leaf 4407803) (leaf 4268551))) (.fork (.fork (leaf 56630151028807) (leaf 4506085)) (.fork (leaf 55433817) (leaf 121510062301261))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),⟨(monoC true 11 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4391281) (.fork (leaf 57269049) (leaf 851768033450220264447797690392))) (.fork (.fork (leaf 141304224751809) (leaf 812149115899509319876720771140)) (.fork (leaf 4506089) (leaf 56351433)))) (.fork (.fork (leaf 5218911) (.fork (leaf 54335955) (leaf 4506063))) (.fork (.fork (leaf 62128917192781) (leaf 476799378221)) (.fork (leaf 141304358985919) (leaf 4522391))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel)),⟨(monoC true 25 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 9 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55827081) (.fork (leaf 43488321625) (leaf 85221614641283))) (.fork (.fork (leaf 69826975162423) (leaf 136905641074869)) (.fork (leaf 472369652513) (leaf 38655893521)))) (.fork (.fork (leaf 99513654550581) (.fork (leaf 4538755) (leaf 132507191861423))) (.fork (.fork (leaf 127008828055651) (leaf 990414902064898750246649135120)) (.fork (leaf 55024167) (leaf 4571563))))) :=
  ⟨⟨⟨(monoC true 17 8 (by decide)),⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 27 55 10 (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578398331) (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261))) (.fork (.fork (leaf 61029808365607) (leaf 117110136316053)) (.fork (leaf 452771472107) (leaf 4424117)))) (.fork (.fork (leaf 69825498701855) (.fork (leaf 139103053717709) (leaf 4227441))) (.fork (.fork (leaf 467805692693) (leaf 66526963769417)) (.fork (leaf 141304358969537) (leaf 26941189365777))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 24 49 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62129722466349) (.fork (leaf 15935667331822084195) (leaf 1208304440598833875863278518376))) (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 460288582399) (leaf 4342113)))) (.fork (.fork (leaf 681) (.fork (leaf 96217938927759) (leaf 62128917192783))) (.fork (.fork (leaf 124805778268291) (leaf 475322802985)) (.fork (leaf 4235779) (leaf 55777923))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),⟨(incC true 19 38 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 43085619283) (.fork (leaf 53746059) (leaf 54428711542787))) (.fork (.fork (leaf 4424141) (leaf 138005152948451)) (.fork (leaf 106113677893785) (leaf 40133315338245)))) (.fork (.fork (leaf 68725987057741) (.fork (leaf 4555265) (leaf 99513654485043))) (.fork (.fork (leaf 136903761928345) (leaf 4440451)) (.fork (leaf 4473289) (leaf 102814740209691))))) :=
  ⟨⟨⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),⟨(monoC true 6 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56711925) (.fork (leaf 47245819920) (leaf 133606032564323))) (.fork (.fork (leaf 132505178579089) (leaf 137997098901611)) (.fork (leaf 4506023) (leaf 58384695)))) (.fork (.fork (leaf 141304224768245) (.fork (leaf 1158778375661147563935220793428) (leaf 66528037642343))) (.fork (.fork (leaf 105015642742935) (leaf 42414448713)) (.fork (leaf 110512261177481) (leaf 4243789))))) :=
  ⟨⟨⟨(monoC true 22 7 (by decide)),⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 75] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62129856897103) (.fork (leaf 16512158879041675419) (leaf 138004481728683))) (.fork (.fork (leaf 4571545) (leaf 56498907)) (.fork (leaf 124802288148579) (leaf 133)))) (.fork (.fork (leaf 131405532487823) (.fork (leaf 54483429) (leaf 114912858316945))) (.fork (.fork (leaf 931005867666333557036501631032) (leaf 62128917192721)) (.fork (leaf 4522487) (leaf 478410187567))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel)),⟨(monoC true 10 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 37933755179011) (.fork (leaf 136904835899593) (leaf 55990941))) (.fork (.fork (leaf 106115288703145) (leaf 871577492225609515379708264480)) (.fork (leaf 112711552966797) (leaf 57826173)))) (.fork (.fork (leaf 134702322065461) (.fork (leaf 4587979) (leaf 121506840682651))) (.fork (.fork (leaf 466194883345) (leaf 4456897)) (.fork (leaf 1193447346517305449837751713954) (leaf 4424081))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 23 47 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 451160662759) (.fork (leaf 139105066262651) (leaf 4522489))) (.fork (.fork (leaf 4456873) (leaf 58384765)) (.fork (leaf 470624609051) (leaf 97318524526737)))) (.fork (.fork (leaf 1267728283084220669928156954752) (.fork (leaf 89619526868995) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 62129856700463) (leaf 817101480593356630685620125706)) (.fork (leaf 139104127590573) (leaf 102814874558491))))) :=
  ⟨⟨⟨(incC true 13 26 6 (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(incC true 26 52 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 463107498759) (.fork (leaf 4342033) (leaf 4260217))) (.fork (.fork (leaf 58384657) (leaf 72020360470531)) (.fork (leaf 138004481400955) (leaf 4440549)))) (.fork (.fork (leaf 55417431) (.fork (leaf 4555189) (leaf 69825364353055))) (.fork (.fork (leaf 41743278143) (leaf 53188935)) (.fork (leaf 130306960662733) (leaf 4334095))))) :=
  ⟨⟨⟨(incC true 21 42 7 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 7 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 15 5 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57252663) (.fork (leaf 1064700371882249584611865968686) (leaf 141304224751857))) (.fork (.fork (leaf 16512123694669062235) (leaf 4456937)) (.fork (leaf 56335047) (leaf 124801751228515)))) (.fork (.fork (leaf 5014111) (.fork (leaf 54319569) (leaf 4456911))) (.fork (.fork (leaf 62127843418185) (leaf 125906229502117)) (.fork (leaf 476665144109) (leaf 96218744414351))))) :=
  ⟨⟨⟨(monoC true 25 7 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 9 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,⟨(incC true 30 61 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304358985967) (.fork (leaf 54628696190) (leaf 4456855))) (.fork (leaf 55810695) (.fork (leaf 43354087511) (leaf 1183547452611514839356069363806)))) (.fork (.fork (leaf 29140078338053) (.fork (leaf 4538829) (leaf 139104933028021))) (.fork (.fork (leaf 472235418401) (leaf 4440499)) (.fork (leaf 38521659407) (leaf 4505987))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel)),⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 17 7 (by decide)),⟨(carry (bothC h 42 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 27 55 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 140203907735759) (leaf 133606166782051))) (.fork (.fork (leaf 54893079) (leaf 137997233119339)) (.fork (leaf 1247918824308831417896466317432) (leaf 58384719)))) (.fork (.fork (leaf 4506027) (.fork (leaf 140204578791547) (leaf 124808731320451))) (.fork (.fork (leaf 65428391780451) (leaf 50467438656)) (.fork (leaf 116008879808643) (leaf 452637237995))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 134702322327605) (.fork (leaf 69825498701903) (leaf 4972590))) (.fork (.fork (leaf 53328528793617) (leaf 911196409186092210184164016176)) (.fork (leaf 4538781) (leaf 467671458581)))) (.fork (.fork (leaf 131404458745903) (.fork (leaf 141304358969585) (leaf 26941189365801))) (.fork (.fork (leaf 62129722662957) (leaf 16404006515675783203)) (.fork (leaf 460154348287) (leaf 138001528610971))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel))⟩,⟨(incC true 19 38 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 679) (.fork (leaf 1143923699357457876775989264462) (leaf 62127843434569))) (.fork (.fork (leaf 4571565) (leaf 4465183)) (.fork (leaf 945862961526514563876414799934) (leaf 53689057392)))) (.fork (.fork (leaf 455858856691) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169))) (.fork (.fork (leaf 119310501748873) (leaf 1138976170883411369896697168012)) (.fork (leaf 4555249) (leaf 132504104607917))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 16 32 8 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68725987057749) (.fork (leaf 4407683) (leaf 4424137))) (.fork (leaf 16476112489837125755) (.fork (leaf 102814740275227) (leaf 137997233135739)))) (.fork (.fork (leaf 141303956283609) (.fork (leaf 4555259) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 4391293) (leaf 92919001391241)) (.fork (leaf 53385567) (leaf 53332555735117))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 4 2 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522393) (.fork (leaf 124801482776643) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 53331750363153) (leaf 478275953455)) (.fork (leaf 132506789388489) (leaf 55974555)))) (.fork (.fork (leaf 101717107974297) (.fork (leaf 43891023967) (leaf 95118293082253))) (.fork (.fork (leaf 1238016210762704572061983604852) (leaf 57809787)) (.fork (leaf 39058595863) (leaf 140203773255855))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel)),⟨(carry (bothC h 46 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 88521223397525) (.fork (leaf 466060649233) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168)) (.fork (leaf 451026428647) (leaf 1049828770395719859609753681960)))) (.fork (.fork (leaf 58384753) (.fork (leaf 4407723) (leaf 139105067032699))) (.fork (.fork (leaf 124807791796355) (leaf 65427989127267)) (.fork (leaf 50064736314) (leaf 4588003))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel)),⟨(incC true 23 47 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 13 26 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(endC h 55 true (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 85222151577731) (.fork (leaf 4276489) (leaf 40266702889))) (.fork (.fork (leaf 130306960629963) (leaf 911196409186092210183895384112)) (.fork (leaf 4440477) (leaf 57072417)))) (.fork (.fork (leaf 66526963769429) (.fork (leaf 136904835670185) (leaf 88520954912905))) (.fork (.fork (leaf 56154801) (leaf 45099130993)) (.fork (leaf 443375084243) (leaf 140204444672215))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 6 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57990033) (.fork (leaf 4489645) (leaf 4522453))) (.fork (leaf 53286355050) (.fork (leaf 55630449) (leaf 1138976170440675999679115264076)))) (.fork (.fork (leaf 97318390276241) (.fork (leaf 1267728283084220674327277469824) (leaf 119311307448473))) (.fork (.fork (leaf 107212249784323) (leaf 4211019)) (.fork (leaf 127008827564131) (leaf 46574649350))))) :=
  ⟨⟨⟨(monoC true 29 8 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),⟨(monoC true 16 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 447939044063) (.fork (leaf 4325753) (leaf 4440571))) (.fork (.fork (leaf 4555237) (leaf 454113813233)) (.fork (leaf 42334217674757) (leaf 767577834835439091427274276902)))) (.fork (.fork (leaf 130306155323469) (.fork (leaf 4424089) (leaf 461630923525))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 445120127705)) (.fork (leaf 53331750395921) (leaf 58219437))))) :=
  ⟨⟨⟨(incC true 11 22 4 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 105015105904783) (.fork (leaf 457335431929) (leaf 649))) (.fork (.fork (leaf 30239724216359) (leaf 139104664461493)) (.fork (leaf 577) (leaf 4563499)))) (.fork (.fork (leaf 56875785) (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888))) (.fork (.fork (leaf 55040553) (leaf 137996964618331)) (.fork (leaf 1049843277800703140339202981928) (leaf 58384737))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel)),⟨(incC true 17 35 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 23 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138005018534011) (.fork (leaf 97318389293101) (leaf 125908377215173))) (.fork (.fork (leaf 65427854876743) (leaf 117110136348821)) (.fork (leaf 4440501) (leaf 121510330736797)))) (.fork (.fork (leaf 4260209) (.fork (leaf 62125695688749) (leaf 86322064891931))) (.fork (.fork (leaf 1208304440598833875863278780520) (leaf 106115557138605)) (.fork (leaf 4366867) (leaf 69823216607263))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 113810124972175) (.fork (leaf 53331750412305) (leaf 124806046703747))) (.fork (.fork (leaf 58039191) (leaf 66528037642313)) (.fork (leaf 119311441272983) (leaf 643)))) (.fork (.fork (leaf 53762445) (.fork (leaf 4440525) (leaf 69827109511223))) (.fork (.fork (leaf 138005287166179) (leaf 57629541)) (.fork (leaf 4465183) (leaf 18144022454287))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 29 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 6 3 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506057) (.fork (leaf 464584073995) (leaf 47380054034))) (.fork (.fork (leaf 125909316690019) (leaf 54843921)) (.fork (leaf 737863646672391243276268879882) (leaf 137997098901595)))) (.fork (.fork (leaf 130304812884013) (.fork (leaf 141304224768237) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 62129454243913) (leaf 633)) (.fork (leaf 110512261243017) (leaf 437468783299))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),⟨(incC true 22 44 7 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66528305913909) (.fork (leaf 57432909) (leaf 4276569))) (.fork (.fork (leaf 99517815234611) (leaf 119311441666201)) (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071)))) (.fork (.fork (leaf 16408563441617887363) (.fork (leaf 87421711769627) (leaf 56515293))) (.fork (.fork (leaf 54499815) (leaf 931005867666333557036501762104)) (.fork (leaf 7129) (leaf 105015105872015))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),⟨(monoC true 26 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩,⟨⟨(monoC true 10 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 48933166964745) (.fork (leaf 136904835899561) (leaf 106115288703129))) (.fork (.fork (leaf 871577492225609516479219892256) (leaf 4473333)) (.fork (leaf 473711993635) (leaf 138003542139035)))) (.fork (.fork (leaf 56924943) (.fork (leaf 4489665) (leaf 49259331630))) (.fork (.fork (leaf 4456849) (leaf 140204577906811)) (.fork (leaf 4473257) (leaf 58384767))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 4] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 23 9 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4588025) (leaf 4522433))) (.fork (leaf 4489617) (.fork (leaf 39729766433) (leaf 138003676356763)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 466329117457) (leaf 85214231748627))) (.fork (.fork (leaf 16084282273381965851) (leaf 128108474212521)) (.fork (leaf 56007327) (leaf 136902151184565))))) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (.fork (leaf 44562194537) (leaf 68723570810925))) (.fork (.fork (leaf 56628540203047) (leaf 57842559)) (.fork (leaf 130303738880045) (leaf 141304224768221)))) (.fork (.fork (leaf 62129454243881) (.fork (leaf 52615184480) (leaf 55597677))) (.fork (.fork (leaf 42548682827) (leaf 130306960629837)) (.fork (leaf 1228109365533442170262822191216) (leaf 97318524526761)))))) (.fork (.fork (.fork (.fork (leaf 136903762043033) (.fork (leaf 16404059292234702979) (leaf 86322065858587))) (.fork (.fork (leaf 4456847) (leaf 54516201)) (.fork (leaf 72018749857795) (leaf 138005018271867)))) (.fork (.fork (leaf 130303738617901) (.fork (leaf 125908377247941) (leaf 65427854876711))) (.fork (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676)) (.fork (leaf 4473269) (leaf 41206341687))))) (.fork (.fork (.fork (leaf 434381398715) (.fork (leaf 4292977) (leaf 141304358904001))) (.fork (.fork (leaf 4522455) (leaf 59930162339885)) (.fork (leaf 141303956250857) (leaf 1010224360840220446634527490072)))) (.fork (.fork (leaf 56318661) (.fork (leaf 103915996946589) (leaf 113811198713999))) (.fork (.fork (leaf 124806583574659) (leaf 475457037097)) (.fork (leaf 66528037642281) (leaf 54225993848))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135804115935383) (.fork (leaf 55794309) (leaf 43433863667727))) (.fork (leaf 4407735) (.fork (leaf 43219853397) (leaf 4489677)))) (.fork (.fork (leaf 138005018599635) (.fork (leaf 106113677893777) (leaf 1074605100974805312646807699506))) (.fork (.fork (leaf 38118957065) (leaf 4473219)) (.fork (leaf 34636831121435) (leaf 4538825))))) (.fork (.fork (.fork (leaf 120409073868827) (.fork (leaf 56728311) (leaf 4399639))) (.fork (.fork (leaf 125909316427875) (leaf 54860307)) (.fork (leaf 95119231787051) (leaf 58384713)))) (.fork (.fork (leaf 139105066770555) (.fork (leaf 4407763) (leaf 124807926014083))) (.fork (.fork (leaf 85222285795459) (leaf 452503003883)) (.fork (leaf 99516876496949) (leaf 601)))))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (.fork (leaf 4489629) (leaf 467537224469))) (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 67627146567755)) (.fork (leaf 460020114175) (leaf 673)))) (.fork (.fork (leaf 54139323) (.fork (leaf 1143928535577249675705230409806) (leaf 140204444672183))) (.fork (.fork (leaf 4506029) (leaf 4538837)) (.fork (leaf 1005271996146404660473263865878) (leaf 455724622579))))) (.fork (.fork (.fork (leaf 25840603766799) (.fork (leaf 42817151055) (leaf 53598585))) (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 470893077275)) (.fork (leaf 132503030833321) (leaf 67626072629275)))) (.fork (.fork (leaf 4424193) (.fork (leaf 136903762026649) (leaf 107213323526147))) (.fork (.fork (leaf 69826438094895) (leaf 4243787)) (.fork (leaf 141304358510783) (leaf 4563499)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54696447) (.fork (leaf 132505178579145) (leaf 4358521))) (.fork (leaf 58384681) (.fork (leaf 4489723) (leaf 4374829)))) (.fork (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 4325757) (leaf 51809779796))) (.fork (.fork (leaf 4588005) (leaf 55450203)) (.fork (leaf 435992208065) (leaf 114912723574861))))) (.fork (.fork (.fork (leaf 57285435) (.fork (leaf 141304224686273) (leaf 62125695672337))) (.fork (.fork (leaf 62129454063689) (leaf 4456857)) (.fork (leaf 56367819) (leaf 106115691307167)))) (.fork (.fork (leaf 124801751244899) (.fork (leaf 4587983) (leaf 62127843418129))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 476933612333)) (.fork (leaf 118211661586583) (leaf 15976165094388424707)))))) (.fork (.fork (.fork (.fork (leaf 106115288719541) (.fork (leaf 43756789853) (leaf 94018647187587))) (.fork (.fork (leaf 53926305) (leaf 139104664330421)) (.fork (leaf 4571523) (leaf 52228882915343)))) (.fork (.fork (leaf 48453926946) (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 450892194535) (leaf 4374827)) (.fork (leaf 4571561) (leaf 139105067229307))))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (.fork (leaf 4571585) (leaf 49796268086))) (.fork (.fork (leaf 4538769) (leaf 40132468775)) (.fork (leaf 138003407790235) (leaf 112706183635021)))) (.fork (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 136905372803241) (leaf 136901614280873))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 44964896879)) (.fork (leaf 44535523156041) (leaf 4588021))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440533) (.fork (leaf 66527500754985) (leaf 55614063))) (.fork (leaf 42682916941) (.fork (leaf 53565813) (leaf 1138976170883397857448144502860)))) (.fork (.fork (leaf 57465681) (.fork (leaf 132503030849709) (leaf 67626206978075))) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 107211712913411)) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819))))) (.fork (.fork (.fork (leaf 130307497500845) (.fork (leaf 120407060602907) (leaf 56548065))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 54663675)) (.fork (leaf 732911281978543932467369525284) (leaf 4276601)))) (.fork (.fork (leaf 1044890912811712427400822308902) (.fork (leaf 72022507954179) (leaf 1252872095844639916863203786938))) (.fork (.fork (leaf 4243837) (leaf 51407077454)) (.fork (leaf 453979579121) (leaf 42334217707533)))))) (.fork (.fork (.fork (.fork (leaf 4571573) (.fork (leaf 623) (leaf 53205321))) (.fork (.fork (leaf 4358513) (leaf 1064685864255900868649226977326)) (.fork (leaf 62125695672361) (leaf 4473321)))) (.fork (.fork (leaf 1010214688548219814063071363096) (.fork (leaf 461496689413) (leaf 106115691372719))) (.fork (.fork (leaf 42686259806) (leaf 444985893593)) (.fork (leaf 44535388905489) (leaf 100617059377319))))) (.fork (.fork (.fork (leaf 58203051) (.fork (leaf 141304358985951) (leaf 457201197817))) (.fork (.fork (leaf 4522423) (leaf 647)) (.fork (leaf 4587981) (leaf 136905641205941)))) (.fork (.fork (leaf 106113677861009) (.fork (leaf 57662313) (leaf 4473267))) (.fork (.fork (leaf 575) (leaf 4530727)) (.fork (leaf 140203907735727) (leaf 464852542219))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54430859288579) (.fork (leaf 127008828317795) (leaf 990414902064898750246514917392))) (.fork (leaf 137997233119323) (.fork (leaf 1049843277800734667185862017064) (leaf 4555179)))) (.fork (.fork (leaf 140204578660475) (.fork (leaf 95115071037453) (leaf 117111747322053))) (.fork (.fork (leaf 61029808365639) (leaf 50601672770)) (.fork (leaf 99516339658901) (leaf 1079557465668652625655670014100))))) (.fork (.fork (.fork (leaf 53332689936415) (.fork (leaf 4972718) (leaf 53008689))) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4571549)) (.fork (leaf 57105189) (leaf 68727060930605)))) (.fork (.fork (leaf 15940171481205268579) (.fork (leaf 56187573) (leaf 138001260109979))) (.fork (.fork (leaf 4325729) (leaf 45636067449)) (.fork (leaf 69823216672815) (leaf 443643552467)))))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 124805644050563) (leaf 58022805))) (.fork (.fork (leaf 53332690018391) (leaf 4211071)) (.fork (leaf 53823291506) (leaf 641)))) (.fork (.fork (leaf 128106594902153) (.fork (leaf 69827109511271) (leaf 4588017))) (.fork (.fork (leaf 88521223381137) (leaf 57613155)) (.fork (leaf 22541129293829) (leaf 132503030833297))))) (.fork (.fork (.fork (leaf 4522497) (.fork (leaf 4432411) (leaf 4456905))) (.fork (.fork (leaf 464449839883) (leaf 4522431)) (.fork (leaf 129207986053219) (leaf 448207512287)))) (.fork (.fork (leaf 137997098901619) (.fork (leaf 4588027) (leaf 1158785629363652716749034520660))) (.fork (.fork (leaf 52212482138) (leaf 56630687948871)) (.fork (leaf 110511187435657) (leaf 437334549187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121509793800269) (.fork (leaf 68727597867061) (leaf 141303956250817))) (.fork (leaf 69826572574823) (.fork (leaf 16516663028424859803) (leaf 4260169)))) (.fork (.fork (leaf 138004481728715) (.fork (leaf 124801482776611) (leaf 62127843385361))) (.fork (.fork (leaf 58399683) (leaf 96218744217647)) (.fork (leaf 747768376060085868192602570766) (leaf 132506789388457))))) (.fork (.fork (.fork (leaf 136901614297269) (.fork (leaf 655) (leaf 112711552868493))) (.fork (.fork (leaf 53959077) (leaf 4211023)) (.fork (leaf 473577759523) (leaf 583)))) (.fork (.fork (leaf 4538827) (.fork (leaf 88521223397517) (leaf 56908557))) (.fork (.fork (leaf 4424129) (leaf 48856629288)) (.fork (leaf 133605897822307) (leaf 55073325)))))) (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 4497955) (leaf 4424105))) (.fork (.fork (leaf 58384761) (leaf 4555177)) (.fork (leaf 140204713140347) (leaf 4243835)))) (.fork (.fork (leaf 4555201) (.fork (leaf 4506001) (leaf 57729259741193))) (.fork (.fork (leaf 101716973494325) (leaf 593)) (.fork (leaf 138003407855771) (leaf 121506572230797))))) (.fork (.fork (.fork (leaf 105015105871919) (.fork (leaf 4432411) (leaf 85214231748619))) (.fork (.fork (leaf 16079778123998781467) (leaf 136905372803273)) (.fork (leaf 101716973658265) (leaf 871577492225609516479488393248)))) (.fork (.fork (leaf 665) (.fork (leaf 473846227747) (leaf 72022508199939))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4424149)) (.fork (leaf 69827243729007) (leaf 66527500755017)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52883652708) (.fork (leaf 455456154355) (leaf 635))) (.fork (leaf 437603017411) (.fork (leaf 68727329169461) (leaf 57449295)))) (.fork (.fork (leaf 106114751783085) (.fork (leaf 80823433846787) (leaf 69826572574767))) (.fork (.fork (leaf 132507057627309) (leaf 86322065793051)) (.fork (leaf 56531679) (leaf 72019286728707))))) (.fork (.fork (.fork (leaf 138004481663099) (.fork (leaf 940910596906454227163330347068) (leaf 55401045))) (.fork (.fork (leaf 24740152582149) (leaf 4522421)) (.fork (leaf 615) (leaf 139103053652125)))) (.fork (.fork (leaf 4309361) (.fork (leaf 68726792233005) (leaf 16516627844052246619))) (.fork (.fork (leaf 139100905971885) (leaf 124801482793059)) (.fork (leaf 5014110) (leaf 54303183)))))) (.fork (.fork (.fork (.fork (leaf 4407759) (.fork (leaf 53331750395977) (leaf 99517413531813))) (.fork (.fork (leaf 58186665) (leaf 105015105904807)) (.fork (leaf 141304358985975) (leaf 4325759)))) (.fork (.fork (leaf 62129453998121) (.fork (leaf 54494462076) (leaf 4407703))) (.fork (.fork (leaf 457066963705) (leaf 4456887)) (.fork (leaf 645) (leaf 53778831))))) (.fork (.fork (.fork (leaf 29140078370853) (.fork (leaf 4506061) (leaf 66528440279095))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 138005018599603)) (.fork (leaf 57645927) (leaf 40134925950981)))) (.fork (.fork (leaf 68725718556749) (.fork (leaf 569) (leaf 52229017165851))) (.fork (.fork (leaf 464718308107) (leaf 54876693)) (.fork (leaf 132505178546321) (leaf 137997233119347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384717) (.fork (leaf 140204578857083) (leaf 124808194449539))) (.fork (.fork (leaf 98416693764227) (leaf 55253571)) (.fork (leaf 53332690001951) (leaf 40669405231)))) (.fork (.fork (leaf 52822711) (.fork (leaf 911196408632676376074215096368) (leaf 4522397))) (.fork (.fork (leaf 57088803) (leaf 105015105675311)) (.fork (leaf 67627146567723) (leaf 16408510665058967587))))) (.fork (.fork (.fork (leaf 56171187) (.fork (leaf 45501833335) (leaf 443509318355))) (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 53331750412361)) (.fork (leaf 58006419) (leaf 4555181)))) (.fork (.fork (leaf 4587989) (.fork (leaf 43432789811215) (leaf 1084509830362490931464203714614))) (.fork (.fork (leaf 53332690018385) (leaf 639)) (.fork (leaf 1138976170883411369896697167948) (leaf 4530727)))))) (.fork (.fork (.fork (.fork (leaf 106114751766673) (.fork (leaf 53332555767885) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 136904835801289) (leaf 16480616639220310139)) (.fork (leaf 46843117578) (leaf 448073278175)))) (.fork (.fork (leaf 4276521) (.fork (leaf 114912724066449) (leaf 141303956283625))) (.fork (.fork (leaf 130304007577645) (leaf 4522491)) (.fork (leaf 1158785629363639204299945443412) (leaf 51944013910))))) (.fork (.fork (.fork (leaf 454248047345) (.fork (leaf 130306960629957) (leaf 822024830477183337389646970892))) (.fork (.fork (leaf 4456879) (leaf 138004616012003)) (.fork (leaf 4473241) (leaf 461765157637)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 124802288115811) (leaf 985462536780692576485103419406))) (.fork (.fork (leaf 114912858317001) (leaf 931005867666333555936184696888)) (.fork (leaf 62128917192777) (leaf 58383297)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15971660945005240323) (.fork (leaf 55958169) (leaf 101717107974313))) (.fork (leaf 653) (.fork (leaf 4456927) (leaf 111610833232003)))) (.fork (.fork (leaf 53942691) (.fork (leaf 56628003282983) (leaf 134705544077493))) (.fork (.fork (leaf 653673446877058986333161201670) (leaf 4596271)) (.fork (leaf 52231030431771) (leaf 56892171))))) (.fork (.fork (.fork (leaf 42336097181701) (.fork (leaf 129207851311203) (leaf 55056939))) (.fork (.fork (leaf 137996964552795) (leaf 4456953)) (.fork (leaf 1049843277800734667185996464168) (leaf 1054795642494563965795006758954)))) (.fork (.fork (leaf 139105067163771) (.fork (leaf 95115071070253) (leaf 4596271))) (.fork (.fork (leaf 61029942616163) (leaf 4571537)) (.fork (leaf 452368769771) (leaf 599)))))) (.fork (.fork (.fork (.fork (leaf 911196409186092209084383756336) (.fork (leaf 4424093) (leaf 96218475782191))) (.fork (.fork (leaf 53332287332425) (leaf 4210991)) (.fork (leaf 85218258313243) (leaf 132506789159081)))) (.fork (.fork (leaf 56138415) (.fork (leaf 136901614280857) (leaf 871577492225609516479488393296))) (.fork (.fork (leaf 671) (leaf 54122937)) (.fork (leaf 53331750412365) (leaf 473980461859))))) (.fork (.fork (.fork (leaf 4440493) (.fork (leaf 139105067180253) (leaf 4473301))) (.fork (.fork (leaf 118211393167559) (leaf 57731273269289)) (.fork (leaf 455590388467) (leaf 5218380)))) (.fork (.fork (leaf 53582199) (.fork (leaf 1138976170883411369896696709196) (leaf 4456945))) (.fork (.fork (leaf 470758843163) (leaf 106114751766697)) (.fork (leaf 89620063739907) (leaf 1129071441495734758279361364040))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826438291503) (.fork (leaf 16476099295160590435) (leaf 139104127393965))) (.fork (leaf 125909315919971) (.fork (leaf 54680061) (leaf 132505178595473)))) (.fork (.fork (leaf 4301323) (.fork (leaf 4407803) (leaf 4268551))) (.fork (.fork (leaf 56630151028807) (leaf 4506085)) (.fork (leaf 55433817) (leaf 121510062301261))))) (.fork (.fork (.fork (leaf 4391281) (.fork (leaf 57269049) (leaf 851768033450220264447797690392))) (.fork (.fork (leaf 141304224751809) (leaf 812149115899509319876720771140)) (.fork (leaf 4506089) (leaf 56351433)))) (.fork (.fork (leaf 5218911) (.fork (leaf 54335955) (leaf 4506063))) (.fork (.fork (leaf 62128917192781) (leaf 476799378221)) (.fork (leaf 141304358985919) (leaf 4522391)))))) (.fork (.fork (.fork (.fork (leaf 55827081) (.fork (leaf 43488321625) (leaf 85221614641283))) (.fork (.fork (leaf 69826975162423) (leaf 136905641074869)) (.fork (leaf 472369652513) (leaf 38655893521)))) (.fork (.fork (leaf 99513654550581) (.fork (leaf 4538755) (leaf 132507191861423))) (.fork (.fork (leaf 127008828055651) (leaf 990414902064898750246649135120)) (.fork (leaf 55024167) (leaf 4571563))))) (.fork (.fork (.fork (leaf 140204578398331) (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261))) (.fork (.fork (leaf 61029808365607) (leaf 117110136316053)) (.fork (leaf 452771472107) (leaf 4424117)))) (.fork (.fork (leaf 69825498701855) (.fork (leaf 139103053717709) (leaf 4227441))) (.fork (.fork (leaf 467805692693) (leaf 66526963769417)) (.fork (leaf 141304358969537) (leaf 26941189365777)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129722466349) (.fork (leaf 15935667331822084195) (leaf 1208304440598833875863278518376))) (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 460288582399) (leaf 4342113)))) (.fork (.fork (leaf 681) (.fork (leaf 96217938927759) (leaf 62128917192783))) (.fork (.fork (leaf 124805778268291) (leaf 475322802985)) (.fork (leaf 4235779) (leaf 55777923))))) (.fork (.fork (.fork (leaf 43085619283) (.fork (leaf 53746059) (leaf 54428711542787))) (.fork (.fork (leaf 4424141) (leaf 138005152948451)) (.fork (leaf 106113677893785) (leaf 40133315338245)))) (.fork (.fork (leaf 68725987057741) (.fork (leaf 4555265) (leaf 99513654485043))) (.fork (.fork (leaf 136903761928345) (leaf 4440451)) (.fork (leaf 4473289) (leaf 102814740209691)))))) (.fork (.fork (.fork (.fork (leaf 56711925) (.fork (leaf 47245819920) (leaf 133606032564323))) (.fork (.fork (leaf 132505178579089) (leaf 137997098901611)) (.fork (leaf 4506023) (leaf 58384695)))) (.fork (.fork (leaf 141304224768245) (.fork (leaf 1158778375661147563935220793428) (leaf 66528037642343))) (.fork (.fork (leaf 105015642742935) (leaf 42414448713)) (.fork (leaf 110512261177481) (leaf 4243789))))) (.fork (.fork (.fork (leaf 62129856897103) (.fork (leaf 16512158879041675419) (leaf 138004481728683))) (.fork (.fork (leaf 4571545) (leaf 56498907)) (.fork (leaf 124802288148579) (leaf 133)))) (.fork (.fork (leaf 131405532487823) (.fork (leaf 54483429) (leaf 114912858316945))) (.fork (.fork (leaf 931005867666333557036501631032) (leaf 62128917192721)) (.fork (leaf 4522487) (leaf 478410187567))))))) (.fork (.fork (.fork (.fork (.fork (leaf 37933755179011) (.fork (leaf 136904835899593) (leaf 55990941))) (.fork (.fork (leaf 106115288703145) (leaf 871577492225609515379708264480)) (.fork (leaf 112711552966797) (leaf 57826173)))) (.fork (.fork (leaf 134702322065461) (.fork (leaf 4587979) (leaf 121506840682651))) (.fork (.fork (leaf 466194883345) (leaf 4456897)) (.fork (leaf 1193447346517305449837751713954) (leaf 4424081))))) (.fork (.fork (.fork (leaf 451160662759) (.fork (leaf 139105066262651) (leaf 4522489))) (.fork (.fork (leaf 4456873) (leaf 58384765)) (.fork (leaf 470624609051) (leaf 97318524526737)))) (.fork (.fork (leaf 1267728283084220669928156954752) (.fork (leaf 89619526868995) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 62129856700463) (leaf 817101480593356630685620125706)) (.fork (leaf 139104127590573) (leaf 102814874558491)))))) (.fork (.fork (.fork (.fork (leaf 463107498759) (.fork (leaf 4342033) (leaf 4260217))) (.fork (.fork (leaf 58384657) (leaf 72020360470531)) (.fork (leaf 138004481400955) (leaf 4440549)))) (.fork (.fork (leaf 55417431) (.fork (leaf 4555189) (leaf 69825364353055))) (.fork (.fork (leaf 41743278143) (leaf 53188935)) (.fork (leaf 130306960662733) (leaf 4334095))))) (.fork (.fork (.fork (leaf 57252663) (.fork (leaf 1064700371882249584611865968686) (leaf 141304224751857))) (.fork (.fork (leaf 16512123694669062235) (leaf 4456937)) (.fork (leaf 56335047) (leaf 124801751228515)))) (.fork (.fork (leaf 5014111) (.fork (leaf 54319569) (leaf 4456911))) (.fork (.fork (leaf 62127843418185) (leaf 125906229502117)) (.fork (leaf 476665144109) (leaf 96218744414351))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358985967) (.fork (leaf 54628696190) (leaf 4456855))) (.fork (leaf 55810695) (.fork (leaf 43354087511) (leaf 1183547452611514839356069363806)))) (.fork (.fork (leaf 29140078338053) (.fork (leaf 4538829) (leaf 139104933028021))) (.fork (.fork (leaf 472235418401) (leaf 4440499)) (.fork (leaf 38521659407) (leaf 4505987))))) (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 140203907735759) (leaf 133606166782051))) (.fork (.fork (leaf 54893079) (leaf 137997233119339)) (.fork (leaf 1247918824308831417896466317432) (leaf 58384719)))) (.fork (.fork (leaf 4506027) (.fork (leaf 140204578791547) (leaf 124808731320451))) (.fork (.fork (leaf 65428391780451) (leaf 50467438656)) (.fork (leaf 116008879808643) (leaf 452637237995)))))) (.fork (.fork (.fork (.fork (leaf 134702322327605) (.fork (leaf 69825498701903) (leaf 4972590))) (.fork (.fork (leaf 53328528793617) (leaf 911196409186092210184164016176)) (.fork (leaf 4538781) (leaf 467671458581)))) (.fork (.fork (leaf 131404458745903) (.fork (leaf 141304358969585) (leaf 26941189365801))) (.fork (.fork (leaf 62129722662957) (leaf 16404006515675783203)) (.fork (leaf 460154348287) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 679) (.fork (leaf 1143923699357457876775989264462) (leaf 62127843434569))) (.fork (.fork (leaf 4571565) (leaf 4465183)) (.fork (leaf 945862961526514563876414799934) (leaf 53689057392)))) (.fork (.fork (leaf 455858856691) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169))) (.fork (.fork (leaf 119310501748873) (leaf 1138976170883411369896697168012)) (.fork (leaf 4555249) (leaf 132504104607917))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68725987057749) (.fork (leaf 4407683) (leaf 4424137))) (.fork (leaf 16476112489837125755) (.fork (leaf 102814740275227) (leaf 137997233135739)))) (.fork (.fork (leaf 141303956283609) (.fork (leaf 4555259) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 4391293) (leaf 92919001391241)) (.fork (leaf 53385567) (leaf 53332555735117))))) (.fork (.fork (.fork (leaf 4522393) (.fork (leaf 124801482776643) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 53331750363153) (leaf 478275953455)) (.fork (leaf 132506789388489) (leaf 55974555)))) (.fork (.fork (leaf 101717107974297) (.fork (leaf 43891023967) (leaf 95118293082253))) (.fork (.fork (leaf 1238016210762704572061983604852) (leaf 57809787)) (.fork (leaf 39058595863) (leaf 140203773255855)))))) (.fork (.fork (.fork (.fork (leaf 88521223397525) (.fork (leaf 466060649233) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168)) (.fork (leaf 451026428647) (leaf 1049828770395719859609753681960)))) (.fork (.fork (leaf 58384753) (.fork (leaf 4407723) (leaf 139105067032699))) (.fork (.fork (leaf 124807791796355) (leaf 65427989127267)) (.fork (leaf 50064736314) (leaf 4588003))))) (.fork (.fork (.fork (leaf 85222151577731) (.fork (leaf 4276489) (leaf 40266702889))) (.fork (.fork (leaf 130306960629963) (leaf 911196409186092210183895384112)) (.fork (leaf 4440477) (leaf 57072417)))) (.fork (.fork (leaf 66526963769429) (.fork (leaf 136904835670185) (leaf 88520954912905))) (.fork (.fork (leaf 56154801) (leaf 45099130993)) (.fork (leaf 443375084243) (leaf 140204444672215)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57990033) (.fork (leaf 4489645) (leaf 4522453))) (.fork (leaf 53286355050) (.fork (leaf 55630449) (leaf 1138976170440675999679115264076)))) (.fork (.fork (leaf 97318390276241) (.fork (leaf 1267728283084220674327277469824) (leaf 119311307448473))) (.fork (.fork (leaf 107212249784323) (leaf 4211019)) (.fork (leaf 127008827564131) (leaf 46574649350))))) (.fork (.fork (.fork (leaf 447939044063) (.fork (leaf 4325753) (leaf 4440571))) (.fork (.fork (leaf 4555237) (leaf 454113813233)) (.fork (leaf 42334217674757) (leaf 767577834835439091427274276902)))) (.fork (.fork (leaf 130306155323469) (.fork (leaf 4424089) (leaf 461630923525))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 445120127705)) (.fork (leaf 53331750395921) (leaf 58219437)))))) (.fork (.fork (.fork (.fork (leaf 105015105904783) (.fork (leaf 457335431929) (leaf 649))) (.fork (.fork (leaf 30239724216359) (leaf 139104664461493)) (.fork (leaf 577) (leaf 4563499)))) (.fork (.fork (leaf 56875785) (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888))) (.fork (.fork (leaf 55040553) (leaf 137996964618331)) (.fork (leaf 1049843277800703140339202981928) (leaf 58384737))))) (.fork (.fork (.fork (leaf 138005018534011) (.fork (leaf 97318389293101) (leaf 125908377215173))) (.fork (.fork (leaf 65427854876743) (leaf 117110136348821)) (.fork (leaf 4440501) (leaf 121510330736797)))) (.fork (.fork (leaf 4260209) (.fork (leaf 62125695688749) (leaf 86322064891931))) (.fork (.fork (leaf 1208304440598833875863278780520) (leaf 106115557138605)) (.fork (leaf 4366867) (leaf 69823216607263))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113810124972175) (.fork (leaf 53331750412305) (leaf 124806046703747))) (.fork (.fork (leaf 58039191) (leaf 66528037642313)) (.fork (leaf 119311441272983) (leaf 643)))) (.fork (.fork (leaf 53762445) (.fork (leaf 4440525) (leaf 69827109511223))) (.fork (.fork (leaf 138005287166179) (leaf 57629541)) (.fork (leaf 4465183) (leaf 18144022454287))))) (.fork (.fork (.fork (leaf 4506057) (.fork (leaf 464584073995) (leaf 47380054034))) (.fork (.fork (leaf 125909316690019) (leaf 54843921)) (.fork (leaf 737863646672391243276268879882) (leaf 137997098901595)))) (.fork (.fork (leaf 130304812884013) (.fork (leaf 141304224768237) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 62129454243913) (leaf 633)) (.fork (leaf 110512261243017) (leaf 437468783299)))))) (.fork (.fork (.fork (.fork (leaf 66528305913909) (.fork (leaf 57432909) (leaf 4276569))) (.fork (.fork (leaf 99517815234611) (leaf 119311441666201)) (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071)))) (.fork (.fork (leaf 16408563441617887363) (.fork (leaf 87421711769627) (leaf 56515293))) (.fork (.fork (leaf 54499815) (leaf 931005867666333557036501762104)) (.fork (leaf 7129) (leaf 105015105872015))))) (.fork (.fork (.fork (leaf 48933166964745) (.fork (leaf 136904835899561) (leaf 106115288703129))) (.fork (.fork (leaf 871577492225609516479219892256) (leaf 4473333)) (.fork (leaf 473711993635) (leaf 138003542139035)))) (.fork (.fork (leaf 56924943) (.fork (leaf 4489665) (leaf 49259331630))) (.fork (.fork (leaf 4456849) (leaf 140204577906811)) (.fork (leaf 4473257) (leaf 58384767)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [984185451792022408108281878,7960519303591570732368105534,64095750325580225478420028559431,3961659608259595000986059673673,127596536630518583376,116292382422731106390097,8451416384296620163979120724,8448998237527640862274719830,8451416384296690532723298392,559878120757257931113495510918467704,147384471687,109803245704,65881030035048251191742142430974096,8212023098997335974059544722,8151540208415268605921169555,3822993396831870252159535779988,36775956629,38386765974,38923702423,40534511768,43219194009,44830003354,45366939803,49125494940,51273240733,53957922974,54494859423,55568732320,56105668769,56642605218,57179541667,57716478116,58253414565,59327287462,59864223911,62548906152,64159715497,64696651946,66307461291,66844397740,170744811693,1901354979503,1907260625072,127989809984170758322,15624128417435837,15575371702440126,1038482444534174224814273,8451416384314775299976958173,303476245283290184458277090,64095780548725715844149396213987,1761687081198,120541450480,122688147698,146312696051,125911208180,170726461685,305741993610885359085577106872766697718,150605435127,148996395258,145238757627,124298760444,146312433917,86238722273439383881367815941645631050595296612614,147384996103,64095819234351943512282986811656,144700641546,37971087502987729356439623719227662,114098213135,117432083801528930587,244597424051107799771622916636940865821,252573684006177816238196290913606439198,2463393257453686275661113176232803580421133733826862,8153984033592630577723019569,4482700129461215894136961126892461297971,125910552885,106551312390378294972726,145775431991,150606221624,1840079802681,959924146214113622600290619,3644632100508856551023087980866,15324652449206601,1797660381516,15320253865824589,37808897559263344393583656522289489,1031704150026294503215444,1798198038873,311057201673539447808240220712296157536,150605697377,148997968234,126769088193474859372,1846523040110,1852427899248,66797251107861371433813862617461,1834710438262,306806014093868873628156406454549713856738529657,15223485031092610,14634074856264067,14682453367886212,1786386157957,281811021314183953288591506789509632390,121467801659600867719,15474204284391816,15421421283807625,148459786639,123125328636371276176,15131114779873681,69235813989854400959545846600083,126764729727234609556,38682501290526603175637321275183071092642202,4721985020816235739213540194724495856030,3268289863133344097525284802975,730416145139295392617681729139864373028979547398476192,70581075010332554258768285503908,1051739546661867618931112,567179788214572678761046820105851312,147386044849,3693336544184603059,122688934325,15025548778312120,244597423605448176703030321461914472899,306806014145044151465875667561346285677531795909,127197027064102097350,148458738121,147386438090,69927305056287634861903425376716,311059716959742275538589418610991174094,14928779943711183,122296565148254540240,135573836242,572681748346290966598018158214353372,127161046494980149726,1051739115552189626388959,8398524109233535368553402848,8345329897430965788102201825,295711850490400802773301717126926162590477423074,126372767029025149411,8371927150906203168004215268,297674348734978722019849352818881531852751999461,299636857868592382736427819338824338931609342438,300618112435399213094717052598795742471038013927,305740289611161949215212099532488085993,38682441475266792854423040603865357403099635,4692738435204877347167925724912043528697,578200166486858018274462315992125951]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2696910372051996686140928069709151710873623419935909870206417958947866921047682764693709876710303066648658570121176390195383630751152403332155595898730744622248624079138354416030956371192516426160798335508905030468469838175851952613076641657123207653734729646568511391083848299953055400748570162049973277604935853555743606424472098436282618492799123048140623694431261755340280881854001291771418388720098955396808636847036736699439020041512364176274654965023008401415350572113276001818829763048287244250237826292234568145865428091271486962405523268980437994197361618207057217468535037082699389916060516208243916617484020517921788724258420827832804718043932017989963406202035125719853679767200039646704881972969291238237745179741091299869553358811976806316341918398717050903639198688016245977672866034374506512835261099504034463999219477764083213546431451850221535697900002477738445525928428193717202575587293919169685494167016562169418319585351213608676270093882160965323043756660599024073651251493354721471974883867518403000388215243717218674140931513617579535487840665024891888905760757037585657338016658661188513881569762041989649061381807643282262281786043928366583381126513490617433430969995089675670308661544639066109129539599845997563175886813484688994420229776871083079152922858868881895325177131425501402900690924361061878604359049742080101678411703441480818363997731867682442560090636457323483054045961437989527374313839314185157953597122840515147151610664505272679042454312833819745192508668465577674334595216297735785887870639784021459528314560277858612631942881638209211512525405870930859389644966722896221985977996413399653626425162685102365967124085014033492037708666957719496800076498399717935177795551258068588616973893423340258338529357391279646251969673980553285446004918065594327683305664783808305585240992208206598073717515399364301824577244586322110410724243335544605608621262925634774489466809307810482165677098304956992090470562073808949291646618064067863360173000721775688258497253825930237598248532719538890429786496501859964992793032036682943848287993103679861507949332831255606052808356709670860818930203310683540571552757323868827720602799721130790720822687164585950375549376402188951230949677955468304504155025941820201166986409767756417788430054144941704256807557057602078041506226551899047171404281655748029009932518060814244965108916216869188443268473740242147231171740016613496164468293547725894145955831045960957145873321160636577793930708229527298601655856789059081152244774285056934224575226399872890031978343295462657044735291652320080207996934715963762826027299272445621163312997901068896357754563100272130136522804431063684127985357026282672308177407882635041513909257716035704580814730370697595200091998661757174395201783211340477043165850352126389736149378888387090986605957327585115442954852278797150277168267772822973897394706187677481096676042205938916656171753522271653662273744024448243494264217509799567412267830601674236206164713332200537619971437569018994366795011225936250799631859248839613843818831687092769468821036263445805598131708507022325884236067429216635302094796195038467909566875416694480057600386372105082188816478804164499075254008752420756017820502179794499699689002618068288631491291419485368323190230575935621505926020315881155481723587833300013677565730800365580153566377567277508168865346149838834734112831084350537707979608941915032577245994)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [128386126751916298758,8451413137669663191098036745,124299547146,124300726795,1041729071504341245628946,121503834854666342932,126764681347112178197,123918058929422537239,8451413137669733559842214425,244591987919667144500475095206665294362,121936281575574475291,150607008284,68800059097207241285037682954782,90989004122520579011160741663113041916900956967455,303082807363423605350829432214898610729,69235813985132034476676201386539,20402606639,1870148244016,15122317612913201,69907439983678096490954147074613,70581075010332608579074835452473,123763724858,15623750214062653,145237971525,120674974606304744007,69235813991036703948119510979148,4736615763168766612058005986942802563663,46935259005056291691348917409258768979621345560441043971487004086464418403,38052217102712429733446032191787620,14730843690865253,26774078166140795978310241201787497,69235815202176403069772645077611,69235818830280045900932190638702,549169008486529847832570688017601145,303082401606292808860307489078749958779,2439314832576714665409562650273912344023677,15623756119839358,121900248380509000319,82949852973047826185738552011429001487106198213249,76006292801014731719675900597689718104484476097156,9278111914186368618124499584624895065051239047,46710264456,10544760679936603473853315212648906312772681875144238273170,148457951891,300614900168524547687631523201601173422400967317,1045270882404120682926744,127596536656289436314,2463368236017573524301948373156901668959524023800476,1038482426519775446143647,297762730957926503398663511738679300768,244597423605445758851427121000583959201,69927249525980883532012458185379,196735561082546016637584678490133959334,1798197318311,1785849221800,122296560900822831785,1051739561584473791107761,14179337922351814,64578777929998067599363836842716,305741993452410899726924217510437196509,34400759437766595860423767918940894,37484250259842012524943799266415329,1845984662243,1038482372476579113145060,196739374185455023465907422772568724197,1845986104038,140938351338,14808364562631199524194012085828302203164725998,1031663868564554741027567,1031694024579704590013170,2463394331079944608313490993815021887235901492400884,2308641085631612934034811810755975228691192,36843219267795362675362925625846748806222600,30506011840789485154589468643824395,8451637450077511537241461519,14836409692427024,1312285674574777629875369380464749965480727,49963280587196272037183398688138736611837412826465441222606517894623972146966270746,69927251863552292394157164565286,1047162827177465470486452871157899746184854482593674135963113333102018295788594014706224436043,311059554541992192645243296406311113552,229802758305416460281721739914120321323277024082114138974052483103061203587942,5988528111917359960012284048749712886423139520675537585947838829361546440814793590,112159807061185119556471,2504638410930206115896554092266696118506363,568964071288992016606545408835970449154111652309287778106543131793786803142862316117048503759449004020674,233962301564917945434110957298710516676,273838817514224541561380520730142053317,6525033002750839411295750286916741163515593932921657099413755286109277681209577509072100928382766849104137230231588952069479158166027725184032405537549645665928166347742,39276873185774001391531499045014133657743288769098913153399329163833161867023312695348137147802916020711178652274644750456381474968575]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 3719258542977614553935021836794767798652053946045132096355310161514787355648327044663865021443181006651802583178782856539663737246529137757886640021994148595041150184912305994296243444420913591175496435661831235465841017752555905554274598562396437267464738913445194483005740334368709236131777208476699681722576648005430240516229838772373508120594192820406230404479945447466197512402118331122133601292927363121282412302211556798098046894176988351706294270326643967965160214176171126499528416691689961003808056429380291253163140360600996509314767608314672224872126081392724343052635937297350889438114898853881464918727383184922873798345415293721137339050875340698404222768830173375917481937734253704046269769742288816921538755022238464401271288202284517367451663669112517898219077911381473786508075547988721452831201048363210865391964016484828277058188827302771686298127172973319704755619789779396877235585980062386210515360839551785951545720852775862689011670975380919041115181354677498702512316356523914210975421808550024254869902953078092985113225534121593282120346929340965676966958023264343073170510558428706699554694547640490645353930572834525969458429396615072837204778843953917295105093310419929646864751864963386671317359015507228329298987055737286789291107130151548809916224644970809895448032045253102956684238306860288065153366708222921511840270861399967430165653252693958127953578548838812117272433548460755033490980421113504029510360118659075812823782956696227727007285697636292082761956702641418506478866459455178057543785367613986599268348020343213244127031023807668713850235081115742975446202734484445257645187540454013751619175822825241834105933454254432982516521226006526485552356599536815891283491000604214134047481342319262394534163874662239746346509354990167414545515067013717900221775205877196638282957348616082511179472659114318897478427515062349728547387411823947070531337001994191947376151059724517449055311312918223151429229975357567392702186930371475916110245092612293946364227763916502572190092749473438509170178974989044615508483275129425155098792401354379333966924967505025213246077297446678123120299262369245447243206903223841099173023849692930188772385233491548764360590592160500586663878987897687050594406116497649990518539325942906786167194146017987135127177851644609507722237946902162945879169196729605251033183877101729812188668559117442712851228996708965684033719924957556378599301803212924735796941128248671028345708840456101491000604638862782907013781933081250288210422483777576712696015237634217167797930791847408586630716863422291077037834805427396116085180665095950612955076054036950946334241616469735010840051075837528806345711387273673762465023506525506556275604302350896836578297576371949699334371263261423772819406837142954298175562044254191966721463905445845900140852768101175526777344915527365813244318632601952708371497570609018065531008721307865664962878214106119426584344189392785576244957098584982861384350123265770199476212334229078726528709941901247586862496554675081926630354532145397409104628763927251231332478522549307784634287847308440864256143529953047350365131902517)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [316485544797274184271344484265471349240145051555542757296798857970595275321787149588199727252337604939849234611541172,4203478855761973901354729131604803010041183,2592649582979270086193606771429789744141470680323905372000313684026251254832655810112315685877443370548600833053575714301,1422514168112126287407554377762293471474718000727131857268151807]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 7671459137790635744448340056398120947746400798101586853267605965651693097881291030375390189821462975396738953655533122074699794982181858985627193015962545149498553553693431132972571689307200059525507319423547685597655527920221581458274362133918160841719450352411821994785147018458253682372622378805177190625163070694315946079256300811730056208889955088334705541817047904874717689861420819683525535175153301260140012475577180467109444569158176262884642433034863552937006343904053857617339868682763919280303706609568572884658709707084725065922165978646377493824287407937942680441064560709563583657268412593866919367008696654348570674988234621205089517713476320435673986950192755993765969059356220543353824244758305122038516420329184879583359083057652232651453432122581175060938587358541645582737247546934671418555668323962445044161644254504368526195096939478322950973505210120618921685423224267187322395541321623635950117767426059935888800692262015753213206103707626613473407061374931967970215820594899648428046880920073550906285689429703183561951916680274551648773035452549698874736911913332085871466575756174496328031931477479496869889110566328361892395459173785607010347315733530779210406847679433884044693521753922343757569439256937331242934593303749667778689051279041197075391465330330121012941847140202980987586070355492638348378594915490227448972472311901556152991129028280643440528305938624984477426016456844829884072092879255522987320693708370632045337451141238636254131792379309965990393396931905454179615578247502010856591150315500140947086515392447435498888240050189743798759198577987886794075086888390105377022944675756138742788130524687377079281037748526423828961611595127874084468607763442246849706263117652679814687528636903936690845871943295460990248594662977605465986947339753226028981262892937646613867868219884118521097624329432649269677212028693484508131442974477328811711703903119885317522718529439365679411412592331012111461222947958410950515376251421390001024679997798218491687383682894012675688508696495837791866767671609041619697871900853572199014746038524149887337493563940753997969438247776178354879269459321246277956383095799581263189106585773713481479612361446886828192435925364497744115739698917712077002847373411973861140966354309757437073771994554574419244753999069938354188172465091819944340895443093451561476587667943756839943078655583624803912776716849437501584141104230093208394068089266905666877536866124025909974217750773420449958897589828336851363157647303367845403671535015531168787637006951757311853816842560979092332755200301686722147641655063219942729392176091392499947407666347175445346239503053857763849425263394032783684047560772680)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [316485544797274180443555514090550505876644370156726729980507041507110748880786979456880740650171038911055903192094263,2504638410930206115896554092240310257161785,4833217762395335503453115127354,294727710329122482856842314450283737656615605822,64551381168808963453445864527427,25151445798269497118827035401328197,2463369707866756627323075714514307663751383418508870,294727503436112868856256979138711479457180390988,2480175281828527252989623023218144979307653362718288,128386078372599273043,294727503436113517893364295992165045769221543513,2480175281828532569901606162881636594535894484096606,283144549279841255679351079270186555006,4575714142308998702820921644671,9833197860365142662722582444608522269206364668666198791816,373572926939855612847598104789332007493302650327950485831642093199,559878120757249813249022404493907607,305741993333568655955527711118776997528,4338039321449963725856814864025,3961699507091521129016755230364,4337971620718603565688125331101,274454940333379726998607524,148459984549,123918058931033347751,303467979844908465599125164,69235813991036703948121926899373,8451637449356935600889206446,38682441475266792854423040459743572257478319,4199311454362698736779508881072,24015571421209230546577961925252786,29857420400348812579478538015905459,3723878398533908730527935633076,37970849813664483375029323816408758,37971156855437289494456716139042487,34400759437766595860423767918646968,244591987919674399236038446894653281977,36997363477330665144080504037938874,36997413008230420575052420924675771,24015403004543931401038843736168124,38782482959815263049639250856089278,3961659608259324778411347678911,2614616411533125878225601500864,4912437462133768681051288770241,4516285764802221305012859180738,2693854246634682870958395889349,3644650234838908665829292250822,3248480404358026903089244673735,3644650234838872628229737813704,3644650234838908665822849799881,3307908780684086572791647114954,288462110706147077643479683010251003596,3723878398533908756920509667021,4516285765982939033117445461710,4516266421989107470946063881935,4516285765982939033116906624720,4654951976229964090230274463441,4635142517454610866992379991762,4635142516864261006841076127443,4991675297235325671585865275092,4635142517454556817199781779158,3406956072347351475513652418263,4833217762395335503453114078936,3961620920271913868842934474457,3961659608259595000986596677338,4575694797429831507103957063387,4575714140242945341170752362204,4575714142308998702820923479773,29856974738307892383682901658998494,11107018054345552226680508951688139331301644001,10527187777519456040206032219439163946605876962,10125714474249002219938788087332641783094023907,1762224019174,1774036621031,1810548299496,1834173503209,1881960847082,1894310385387,5486784809631421341623958738668,44461379309302662587322272380753645,44785977091124784314196519618746094,43812421430149504133847051557017327,45434994447018386152554990564087536,44786076203709068153779755927017201,45435113311025921607346067968169714,44461557650050641426996599906440947,38803245693227757678421519636638503999543028,2874872264247390952104575085562689161172725,2918428407213271075427887035313955492239094,4736724327786593931330864671223300691703,350936555694264008684753275828303763192,5397653126802873961831221794554,44217990394058842542234905365321468,44218069622222537542325996582737662,44218168734806821381909232891008768,7883151592712914041070688003,139865724676,139865790213,2836760639152245844196677129530331121489671,42269789607494636109080268566763273,138791065354,138791982859,138792113932,343625801717446971383782336996761868046,145236924175,43893650181148394655126076870432529,5556109451831402637018309695251,45516064608692549449367529447626517,45516143836856244449458620665042711,142551586584,142551324441,43567685481380364176538565123381019,147387094812,5437267208060006130627993769758,44542588175880964269109152603313952,148459919137,148458673954,148460836643,5476881289317138299424765744933,44867027501375695995801217406474023,148998493992,45029286778204909359192795416762154,45029465118952888198867122942449452,140937303853,140939925294,140940973871,142014453552,547221897164575450549104420306556721,125539552712201344819,126332283006326478644,69235813992955435547764557420343,20449310455514348980542587334955440550754389723998951225,124314472455802132282,127989809983096887099,8615846824533484254498002748,123125280256248846142,1363491687994655295194305403493528952495359493558375421118093121,36843219267795729181776880734129774940723013,20581011483309967300662135147549541206344407796368381767,554523564621892117937061686239762249,554523564621893003380777224298436427,20581013675562423297016512512497912166467190475425158989,1381570182393188880115695332708507374727167746407988918059374417,20712714703358041617136060325092012822057208547794589523,124710789224084608852,125539504332078913366,4586521565243464228630873813984763254617,125539552713275217755,4601143073207005451210001295472451393374,4586521565253371375722615702271308928865,127125013299914676070,127989761602974455655,119053577583770802025,119089610778836277099,2446561234797210523110083674248618932950493726611310,2446561502406152905477561379930793122418606846613360,120674974607915554674,120711007802981029748,164235002993937115360343641973446269254755120198856571197303,8100778310805555430850566010,543652193074331871110774166021543804,165313915777686195891556196268150291838634065285066529019774,36472992052585609469737219363277668569782146,3049092192575986951805936803254530428999556,2967424424514961720574726897470906058250119,3010980567480841843898038847222172389316490,3021869603222311874728866834659988972083085,219333248505396126329505793352906413967,281816538773390250736617320422144317329,304413576891686011279253352534727825300,34401264526975211570229864595396502,34401264526975211570229864594413464,34401264526975211516177872167638938,34400789154372610601545474997753756,36186334530543126292360011998664606,34238985495088146722386423364818848,26773998937976510772478590708946849,40729594281769365617581106337093539,220661827365028850651958753277446887335,3005520094411442905564027346306787143686057,2983742022928502843902371371431153978152875,3016409130152912936394855333744603726452653,3049097510705073143356518418895975847991215,2967408469316297797656129390274429104002994,362234994638955640049776236956856424373,3054520755248058044302753289776961766135736,356911753345538916631358250414921553851,2989207814126987973786964487987984642774974,3010985219048204716938492022647257755359169,138254397739697641925968771811759232963,1132582020774673485057561870645615002916805,699389860109333570172621569175403847986777805692569076581723281351,128285350109823019194969492106852177872,249905248999732955276525489797707044818,269850890078505622205132797574035642323,34400878286055439148925267734697940,613662988083073577086339528817298108046152863773988827,1048517491344462476842972,8533844406189608695457748960,69691375927705657841269740214242,271180036964486970131713954655714940899,1051738321682768973371371,4269898485917489133,81963795899049060263582316836150626851599763541182996311447535,10005346179083137239206825704513470441249777844325100296177,1200322533848503397653905543565075848527577961305217013,568949567110239497726448377653204982,2528407556562260939591804200213222799950701691770871,8478009210553279853588748282,565379863012743101186143503030163451,567164715056655078543100153860986877,121467608145554380798,121467511388531136511]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 329312425686589936702806174351575032030700087404619817166137783009544806761076809537553746338353572083988496782975075612478712044155164798975988146931870702605709646656996074547666673764803711910120379704381304311948762279132949639190648986838120447310204700965437843527704929105581573746378468625061789576622585790133293915073551676445376408558855509853692556005582150089117012068141859279210586849324554201979629864464260370347696418854374088009499502923999883097130664183309764739650313338639196957992475366432538909020566597567373142507791076466912724458284182427978119698702486488768006348900624238688419319109767255766179327766414112585769184776380789625035843027798647550837321633894062134933842170823045087063115002111990085210243977131811453666837059104992234429030440016559226429371855771359413060728307006476947880661508330070621833597507057007750463555537514653486954358798329274428114862659172847417866863712111548178229729391138416212175702217479911155657671773387528189457759318876673611837506181529429245278083562882014087947122135265313068104202661297985783593736646935940075748089131923062354905475218527875247814867484313365398303835248291049094312194034377173033788644876158936023042460816245458216011024524021154628367422213848573033296735176473914466145221451297619241172537558737575261740599094358731819702353472931020900257250961100700607771263935493712735359166395189732795312821302787678305467610547932619277644697426148548136100282950457409423682787236513210113638453470794942055444031167510529967759445746332453953542961519455648058000053181896309659167970370179779089488299188995808333537688481352492215255767150931697348857319044329286470497391120117544780912767987889567868298469799408516180494372491112020984650390467395361772676600162935987936276021867167017875804918239970989262682905513247392669270028727404817705024205879068934620301384182326980409857726902971125581585212954852375399657218517821777405957909358447450398288294052867157559795587196160697792511648505778696437415927718817946961366566882543937746173070809354383337639755652441707576370247243629851024081366703303846309583746215182286408515017729226841025727874191327328586464103358789110656968952938531682182177230674328037867450073200162446559589936242230542323006293648924394213879621977830998690953798362351085017035201515506488793280315940029270587353573904530295424450515193797069091306931882816791176643067441529796660778340165999187689442889708509358787411775840721125467836412710910914985459600424294321135148233809719423703946698294881603617319079843854930443426022293479076425194414424972195067136137403440468105490527796487079805421615210046694658150228064138036700116820529236468324368421149038296051209407788863681220781029335003854200750210595236304617014698168489275902923529058547471735758707892579189128761616664368114432046706296371711459609760793223724343956197882668147605593989636537521988384538757336390762751687106402593516819089068786195862570892952695653687174544678798757009181412424922597016619430182335244380219107044007460706157298833337830494509818247808811388497312305142269559980688455794538104852654667559084825334526483374335383480020024239739352019095403145353693972036888528363140487316620000840613883471702518625222536382833003251317790168325995524510955049639207502889575757629824289352635204976503216453083429719031945682074320932401917914368686594693483642375619223382766387005709076683503556502324556278407004455381166804595311267496454894122763729706826434043923990166609847391532585383130370767943642251273158735364653616240811970814300521626238251822604578718229542519606647147437747965084045224457537728923014206795610494468140)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [8151546701669182551683340288,4601143073197098295116248308012542859266,69909257002875334939249959606276,8615847119681389467405228041,316485093822022964657423618962793620272544305471021566605897390367132064258839740283392343500348278211484140731209807,291121621600943313329662244648699140178,32453915548341664379848678221158483,68344497162750221343874805241942,20179914781708418307435938378439468469591596876370647128,29856974733472189069246165476153434,2528404835860443725976560200831394409621114507597915,1051739150345117590460509,8534839054684247048303482977,6106183671488557515324260701737316756078828365404967114851,233962301564954213651421278132505647204,70580908382810644895949970020456,169727544830420426804640896627523587605098981779849223444587,40242687687381390667784776989448301,559878120758468183801602772959041651,2414425013565034271284874415133313905453662042429558,2989207147565264664949718650439538203859066,36472992052585668895694808339989382037313659,559878120776602071095822210579634300,44866611522087620568610942036580478,162052959838265000531705310262532193951332374688093405878400,8425041082045989695397927041,565394975812547989158280073147684996,38133366595321380386980485113419910,3010980567156293577258751758876491555903624,281815159004983351772886099363722729609,8424816769656296485252339850,8478009210553350222332926093,47410067303607049274180023143375695614673243275308756244469912,311059879060554316209290791732513970331,112692685562221422453917425194896618833640752834509375247128736,308643168439995572018584381779754583564553918625,29856974723800044138097053927774371,94225387176225045091454045822139853057371968717903597180683539294820518,2592649582828926664918225603700683181177250990585798594271904800909576985156170285846554868479068298728676461804232218791,22068053987224314990913578076608681,8369199393371902084001929388,169727598727312522201663654989817511791026770331265650497709,221990243905959997540595032722611050680,772094465794574496959011806410387358098483168715273276081733441980580665530,4601143073197098299838614790882188073147,529029348126754341461529853155186876,4333299087964585534618404165182371764414,124710547331526498496,2504638410930206119524807686988434405169364,1041729107541934894618889,29856974723800044570458011318130954,1048517509358860717889803,69909257002875335211928843458829,576495772315336434556851234006440206,8507248038050211569595914513,8507248038050141200851736851,38803245693227757678420338756772017273739540,38803245693227757678420338630653635521321237,6447142319150858909399628438968784335948593813611536967681907788075059638278438,37484279947431151083997409745246503,567244099596145945448374876422084904,567245862637950685594807562069449002,2504629105766209310339425597183171434551598,37403100767231881279788628933220655,4565791277115548464904764070253,1845983222128,8369173125208409307160058226,38687945808396337934290738552316942659000692,35993874479960987539138376892725452395583861,169752217437769039745943613618941053691147401288554154301824,568345401279506871302827397203494409538756679151001177776877153522837654543884173131398087015065293855936759078737172517460371,84777220636105822507281525392658216848435351493012,88065599320100354073239816266269853642661199714709,572063841086713190765584486416883472762380701381090060871749091558588342085865732641949651884362283899902643632509238485555710,2447661063330048512558321543422146528449901262346751]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 140979477184922108799686327294360701841435326710482222853902959646360632843761805746723712819109208188885820678160127282554122118061452860274434063795473219751887257553991928892812870326881036552768078549007358557929822237023364211162023729475954885041172901384909096012013167603193542734888063416871030374752053393609539740969887847240236979651663456722992062569082525728423898635774073741154333890959725301048610398070262268933274194433499320437404526326911611977586298306512415587786362302177559786620661050895611941575914648210910798027541193551753854691057375236815547808792769614220885672411812095678123304855660334296214397754997212265309730519116382123529209958995579533317585496523504131609158855268957298075390001728169369801379060042186299242374771892120900879352869767122390892112328306908501955352358777998040159129238914805591773984416711024018898761635405771881798188260642764873081631029487670329941154619148357133540825974740848005403322893707159280022469717970985690709521970991123714446742991005256079610762031190532427857143915920657828993854028288755290481272623153355834016385623776667208738060440643607458290972597559087102997800673262037132400681902014446932921492202365302061498177807750174765277016601529944185892056941759411792840678281415083826652119363047375950496719459658423154623935856485478150816302326193258149018747087722315534158684834469389567092545804467828186669041325085238880659143816624336677812198024244028898046276212407135511652953010219556859907927711591044678163043194118485582960378218681892924856558907783683634382818069678092391743063770064911656301469978869463012998039234336497241847033033406021104676375112874352601326286833156111076895149162724530209356363832756252786745537551032668493930110238024367223915239055701767678589517477410244641021083318164885975463758849088918759196055282055902149083968054964228955529828972161589709342670728140635957344197799216639974298549340790412189636360037621107114916980533418313678150799034785736809632409736202369059838821051114794873930893476242635424979330042212420124118908617243399306691380065284828791185440053129108810674158966981374048778435025135013300380635550023137828228491072248813965550294726847085717313999914282635407917650633888562649056661394427956918973727151016904661094267154246350456630230896955466314974206741190261586812055119971241801581516179098424231975043085243678511500809133975075231791484132863872654635638957692684565193751673437753519777434155933378224914273815082418194232980857316289336124316845717506482446453716488837126322621721137186133191133792343391290700753253204764141628174020455069316219637137957443065391761119086547784484036997306103017377191528491302508947244635397424322486648152454141662368024908554445760226578012279597114425859131421219283750952829707877887882821403119879739303054600507032806058089986439466710118552988615149531879843885583860498620073021612153375784773093644074955254648745046529042644009971218671093800910366933078150323257724763970433698045617029208346548)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [88065599303766800461034770020027872485936325564957,2529419430956041905463814475575680474331750831594021,38067225435891838160488710591369944214870567,169727529877431889180158081332230656953364336515955623565870,68560266232704719419555097451056,86969250149989059298924729767642380285697034983986,305741993521735540893473452034923829820,3971599401071679767019979741757,316485544778894835089244452738716134522299716410460507030199507423721438318278103361976339932375558201269095200037441,169727598725120269745667300612452563420066647548586593720898,37731153544924371999155402544650001451356125863703265789184313177263048558504873340872915826396223550665628162627,4677450348870318467740678905837886708293,308768000409546273543840592496211931698878585417,69909260629505039838295317289548,20718696629559637002780267888270076797060153889377065549,69691380764739191543320626666062,668118443199748233487358887487123247338690277901155521496604482127,2510068968174556502761353917886132627806800,10750195229504924530900638385899874640948468317,13462192202121359847001220799047259119167702938662655924830,20721706229928632769135362788915068366131907546857347680,20721706229928632769135362868149275509494318279295408744,4050791291088142380778796620393,38803245693227757678422257506401452381608554,27098388734990814663153065205897836,38803245693227757678422257308210083428473458,233962301257902770176578692055997323891,20721706229928632769135362788909023146701995238279780989,71676130164859934874589024971547423933081224405923713601992076809818989468263796999143723318574178122414053081919605545623,2510068970770784175907760409381112818539169,2576645459536133179916172418750414545894723589624125493143685989384041162210950453478098539546105898431103376662020392303104200227456853056221,165902421007430630589695647152463485231051963666985352534750,127023689589822912226298560568687379442090592046294464573535742922083499531716239358110652433929601406520630008,4686346986182331062307366706563587303802581991948263639582510082460293637204080546125538787239240184584842104656523729884648938267,52155274410878335927326840701362875666628299095328464895110295665155369186408962856,4686346986182354458751668137366489224047621268940775226901654333778937933929588680422426951957134875793446756796384656654677941090,233324231588355066380661096361072568883250586276345118813972535091614445346408517013110534002809704,1390610165232238099614134030763306738370638847202103193080568701,311059879060545852547961868610879724433,4686346986182354458751668137366489224047621268940775226901654333778937933929588676037654403794802102044369547403131898096370424779,171419922791984794872459925270959173231947947782606516952041,314530186301393907803739338727270405602668251674919487479712906319334112008320892018928332005531644050928848108997811647770330637241785343]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 34105406198418657272523153037905403528967058021632940949050595113384332271027158497124320944881293009812588616817757168034972459175786833154120694973266040683538460052385861891668736058247775783158622968815720760351503850210921115881890895931327126334189004043851607909564588929630356765447289388274590683018335848222025789240351860265402927496332942241762233346020958704372341432093401480214353258739713246951918646468706240802424985629485259142903669086192325722609371692655143778312805563595987125157949032480938955046701278672018391496225835735059835131842721699250281275283236795729108029538133255803521670870580735716915022475615871308814719573950384490828919292688438172285430250710732997529237764357298966871080133025791190381700335754770142353093691355539550865938134628800261298366098741046793358781999793505724672778848111789814846144102404193570350049328907845184590726076408408997496488038956089808760097987513894210062085071875473580061779625268823515560207317017282120723025025342751719262426931181180837989730652984480862518898931312190890731574527128693015261709576214623129491599781098573023212400233204394164079308862496500695552790875918270141552009180838248805667263881095367934992672473154710174446266906916017477717834408286810473054557500736133548878755868819993097224386536458448210660476092989741428327464425771539640577596832309096122172220117180933899150305118430125512305213718073920314667301636190014893601877532266123875048532912717111826584567802814713384699190385598133778261465944037519477168364065672718710572077821508910867322556984080047437828381025620343361073095773272220685495443778395431100547318069177407028756427697736754336134927398160690201977716788547748036076984315875622068017912441392665681745883389860721005705459375783346440167473016221075042409514008808711995710365028627227576333847981436218229644495595284643941844997881869497725265006890687173272776781237488680677085587952866709397970011423319716200974180421368742880824216768081138299569295852631714641474736138073484351826809926065473967697704812858711557633046229613889575120878373710387190024633313559270414660350618068966967779871735367780384800410306259124052497355577517761723114006719339298742464388411613576443975674579706183803644486262580209509143431473340550596230781680430687393978042796094179420116082311348099942354022857955477325230231368455616904643034600807912625285389373465966829704895321143078471159423775533197058963095032261648802559246798603735236341745453985528843622337994517158240202894687098115925728804773151779037583195142910339573028344193513008771812593290567131513647306642620960910469356891489466124999160508371032845111938769231821110661795919691335059546403589379930594959866262744070818754127165643604746203616021894259548656201508945548393661009474228341778712433146851796978657940623257663657443956592758907757892717007885739533105889815112015284685774630775577902016865623001296905713633949)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [93333026769204841105134687100128323650093144213287427542251507205708992,316485093675216654965784015300837639939677164681553070569031418029900716521120099812620097424843162169070643400776898,316485093822000566389148592043930177239010728892533229875801409949106402241883163882283125141324349568118687340272835,570911811031785120832488057880517831,169752217435575359889763520031282538038665948287669267504372,2439272291520546181833897151003737662168309,21315083857701155874132359452086051263579278645962696690645010575809065982919965263728252195231006647723678809608084191093779368154014854328458541,69832019242888997112257141036199531846182686015459819257561268410191248460271073282124827113774500359542849135721463258465,570911811031784087796805531636145508,16876757536584184805416109840309605,20718694437307181006425890523321705836937371210320289126,169727529870855131812169018200254639577145529298758672686440,577682877372463777434701779486825118722470003643843229721861425579534267898717341816902441969324868555890275628026240729980270,2571157996416705850811686707949459252914671842663792,2592645885283025596789680054481664754682304821929894867824296627312427145506295135299139713569246397174712128700403522929,82949496123009036024259339172263595141234641116565,1924191440157815650820011098602058517419696570186194820708421780490682762281799245056937099788757867974,173989520115618166283477450740342681830030710119492955126843080470354956007387361665884204442884089731018610917268067279383404001,233962301564946960096539601573296217570,11390226340037789137928426796463227281009790090091189766027393211875,29856974740725743986883362989514212,589994906426916511236532617816877156229285468358002764477300633600832121650423485865510908625490196975422746834565855696180504541637295918456697052228328938,99064258027,6378528801191823144767247834585651312897323557338631315948399289817760532048032776246146466925090189931832823988617389403007584877470066797190683148090877190946919915007]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 11691379467029141472785338487998116423438783671005646154724291036669652814875019436948262298085291010945955233585427731003922954749584381175527672096754738038222906477292212062316191895665077414653964543858639688233345821821911549182763933671873372163115899655074345190217136940874173138615161775261725625593094566468627393548072306639635095106364470023623522751690545702927958150913088675735551976454660127221017887695993892606317891612911898684252227188724123888680441223067066749058792376394364454325359597598042980211126939653476716996820339421017461609669960716590514378012630550532227639678593318039961447073849279641545712092637403224566508656402414575344333258724614432933199489655364360542523460367869166384845104925291556109401595412847409845394727913928554477360260296318796776605202029208237957249471591772532416454974520173644646397237093631650537008053425174286486711627290973613723520312522017314579471151329201690461366428122493204481595910728568945011009075857120765317560673153908203392340293094020328864671003449679439823796073202799630862448950861914560658064598815559339285370982582671191753997535741383848955277736343518591486070974220755123540325089083781994762213235715267411561606282359466903088737188380567412895508098531776134731410611979024334525057493240119873942850859256055136962169592489039054213668063627972564088989122876082318981584758637826282833263511987119696960304389307640576011765385590577774992709370851803284569362214610482505141430348875270914377193066377580379308643055899845915301288801277140808987214098005923273770116752016470128154764191767259292321391942218285912567524934748441083740418395265164592133585238371018797959590574266908950417236477945568982200560461926064223191319007421077478328953648967376604128908214351709367341927575084412712934625956836245386639293670467433291036002733469740538925332606562652708124648158304623598515275933281137244456393273847409497814739974751729655339714751066667777678973021533440952331866661931472220415035886553169798680708205238239151306305253082047379209824799881350742136613985177712889093319115914594661793023784390458796813395207659363056707561321326939903760281799330478989847357040137803459564123169022641998337136265841899388072544466705846140797398670028178381376862245177112559170631582805737393385053208135114053499233337679316826049718892393276208695369444602355852647935462017079131717624916001971384114566586612681596646582794713043918200927111485564433518782776489704919416966129698389629914516886117300113853642574966643051291474073426592690167996929472442350362143232750980509131738727187425840624896740362273763757130276051992233886362718622407172171743485881754823196758884642052903541294858878415991940716147227709875818704195891732230300522629963440597556544512973142213149955209918176152)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [21238955092238545688901055998576987528079920668883417373882211971478876465733835266370187912123288633166224242600139540242113,154937015138809254694170919531910883788521989447364,3307929330356966651036255100615,2618775939384492021483215803750424617127164541440197433327019926301986499989787783583909049166522228677199813830810140022453707852668282707680,11225773944185927609527041989087715186039319899168378533104783143906170958232427669285494688295432355510421767209329127856895720693214139149043929549950263017,51297239830987010927253447518200641429313315051363550807482384775809506393538535216,2484486035452365732348993690130083810421761887920963986706572982180859596709468788732244247779089309845021255750108308223319294975806,297762730888598233683335595109912682303,2504646386298061983148020118602669902372675,196734100451948944288804873913742073710,177966007217056598612347537190248125327027367134225253281073570044359382935156023527478554336601465605832663374364724890266791446560769434218160824202,317620749647430401280254053907594785046408110313495454198063177616,2592645888589828639859905265974983168952707677412415801962662325263994699669214451647167885940135095453968651544007122833,2009193922800523501053750084256270831230867,23238743155935197955665223674300670464323133397,1425322148787144018194247276464887249551611572325471776855980675508624203035494869535677618429044452352287192011103136489759490285547,1425322149861390251616055687674332030127423222360506889125694141773932161543211974626316222932138838078441258086562306460273080377338,38385013234928676534170300546414731602416559561432233689430600191849388421023893936108920600522098381779007953262702928785784457764860,1425322149365598275022918134759812783333251522098950022486228368375436785808163795743122381401478125169942649628143742170136511094783]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 660581254630190819734733347798616014709690784266459095052810923606717791780143519987578500140750580564160666897073303735586503080989278920426443220029946896226245596824451666344346833996755123497752893157301779445944244354061251191014405140817329883549016754303169075142756057240125629965743333044888457876237871608215376028182327897274021964398391539793590413294731283021432913978760899745400071207682293753534519371808003313039482512484473230786404883285961436739933430854929449372039437161780351696968527282153460122534262083065482264025854500701287649157219081839145754567660859785516033524367331347822246814742689320930291013904023163558549242138717495470355954504955791367163718825212439041514709998065522108936357334280987119567945997619635799618961230420063943620315245143415947566822772078138865959127807711932551951269901562992461264817333219780046823136414946195331915511464471711193796686757804982834371365598044682633212258792705425508772707793821248129329979841815570253009575572696259692820760151460297002115181872546319871406053669228745248749562407144932260136890143708072420086330242945159419697003507999199587260868263974317789829991330009918689780834110018157004821587915575260803160421019052097251279187213114932116008531129487160186035397734749298843004683081303015247707040194959442802110431665588019338708391557141023474568505640380024510590489811515620579733367320362390348113019161799496063999808255717163082264626807615035491451480035526479553629360382699479699025566865087879066173207493892266460103253983865163871635695322988052305625355517861174566022368174606021730842205993233503765203020151460107522132415537672597353938073273081025445127944304048846053961284733314714848302593304689785676496208556841069797034260373289460985387559929442373364122816509455451462870314253889145573912904029468839258764635713353729794171559170357487012298344655286090904214876711803757886047805563528822146489456742689667407042571004979345350829132003703947098908544002477034789501684571645981783600839005247732118088555217061219094279695717728980569935164330624321905803785711022125232265916353889273697504305178554014607138472760590806494235390300633396251610116338367535556715814971167661771047354124996665101466257852624736501799131138111607622183063167285485337299077297456144836308856362793050464549312995780645810427419150854881229416628800115599680750062655869644949157717091036075503871144436221186270844275204890509218936306964480639796243647202284523212072763271928254014863978042299430671775544938214515869519177166999996940916087924601743756949457782173603909985542206831503926153974864426105739069577612785147914830698371182213050376080207492417951792486967464637570474437832356481779189229019053218353686347501092429098879524873441959252820434432984666223985982001302912776118774125087054556414889802860123937017)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [281815159004980933183323050761953779903,24665990914442893041162545829457291687306371264,111085747517962432178375463102555456231118549840726582411829441,317618740827749517847076151343322163489963219025254687894250725579,2592645885283025596789679687326292422861318431979219488959605697795795417701567541506705984853151006425410105678984487116,21238955092238545688901055998576991603146641294186217292141352439920750229393095463324083438845054297412694957983024772391334,7880733741073656191928869287,362234994718233369408034506071582581161,8151539913789796376506343851,366887292782708737477606301156369899949,2967429076082324603288062675563905038328238,165313861891755362774515207196086989182886850292417179001263,36961721270170246250559666186429124480967090,5787361725185962923444386732569228795352118230907041456578,757343214718162339792506092133307110483648857649291717,2592645885283025625909095799594270032601569329976228530950715285854598185952090884597008615093901352211622480826777838040,3021869602897763608088399082635996689441242,32453885830527166342785341260571106,9144400007775491243421273071796042681582363112,8609122225337674333951574607970674652257198570,34400957517845468795921689612591596,578199039156478248738738522048012782,578199039156478248756772711766794743,34400957528725801172453352184947192,8615833542823565050775151098,27098418445551609776146908988252667,8369199392273023774923530749,35487471838424960395647233233920771932398079]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2565553958792650537688266268986791176374324598903015588387122316205139821543357498825590712348270147154770695904870131398761141896482068157316187357850936095939677118957230427823252928679173723471589537380707815510364177906167825924787919222487204546505220260923432731198484535057812315886682826530793217811808421153230440408710747940777296367390714129400422859121799171787783291177197872662362615491088180443916758493669025900203384444312884624379074933213025924362258238212617742583064872445544933274924196431234645181771499245349559693588348946364459288747170989909116016913897738899148250755086874854779938435487675507446398753347417359587843509811883262707651862745738017597404445090393926640738743986040985739673377951555174360846783307523154559605844458511044922435480209721135359164398305553474258760540718421690384924206851818299559489716906667750274019776610969421889402772513190071462961775625129256788987273629890720746977465603521121078385542254316067577055913406755717555164057417792880653579958918264655945494998552480844365505164947864761967281501812680618770596744463908592626739091412044334481223263125689593217433816198796322763282089675278746055177193294323986642421229306276688027895086511551165687313506538401670308930368248605348905683591054316392239582724160230440064358451882677050305792278260173561037741947585627603400426312676928489096411135750965047135815138941964253644854844394731748259051482709533571176708443578580223123062994746687003504841989000527847559634684834335869373639659425409245506826785181572767248739379879666662580369807416039006658688576642280856788694782862922655841026278205693578658056579302004227922653737741613690382594885781524076714483021780152790442009711485594701167583604408649484430324066499436861308897140311903871030736944989558860620004335181843030684226746686097125577462268699813538297842792942060000177188023905754700930026410274631137922335265310703234406660222779802917167013454234797866751580257580789114228848428560630252493696429921525992858027383184649429978660547030316501423071040022332653379436630649199091280270623543152919594659400150629846446374118288520876225221577490262391275470779975470927429924782877345118993039747887968564577416589503790638845172400242026428026384825451715139992169173157944967152738785851179686715065774354588672853857660187231316016787996186628808544198165378655698234137563892599212590059733574630857777019479019236403954655809233063883391518927522513973971965468931344276049676325766934847974840165187355878271065330155184721018232564883835332380170224865914727339193843135538916938120915810108655582611976532720990886319819739822984104261185047958444207926927607780949599072541894755154305214507271673298854021211813507472501176480039639713152749871685458012389272759134742055100535227757292293527292538846500805567623400238020218269192004447306217900533838711358452)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [4331966777151479587148907540714623181312,3021878244745361314858859978197099522040322,2967430405310508553880243159746167185711622,86238410063006605020699875495496520459366093431303,706465055102214951428311051627794108202675912525586964,265863530837507261644136817027384255024,1344001663643647761019131606672297833674544067019383349,6302384993566182662737658610042236720600201913707849949754,302790409756199321482582093226342298154254311998,22068222383337875112896821497045571,29856974723800044570495403303641675,80553924677041616943078183348073366783196692958853518541103693,29856974723800339592255804840256079,528804429267223776993679060678845008,27941653058685646477376584954741949393859419466962894644941569222855467602,3644650234838314113696827482708,1116259766574156645925005290858644043211349,659898153056634926764460675364199457749967191645405302810138288727,2967430406040942752696154964602677319803480,2439314832576714661781899693642702051615322,578199712603116866558250497722917467,1040427868504862787210625373848663235378032409620052068595812050348706594015283442523863611492839341560472904245882,4736724327786591513478630894235364532859,8615837084598515163938792060,37212286064288032692953225855205247503409791,1050648725825094509418400386940202615463951487902836914202322974063963179524508670853511991567447902657429731648129,1057562835188780674441307017817150423672545497326823007901685238684154002894446078111069121418692661719155748217476,8451637450077652281172533893,6302384999046813802728545526911238257317093093615665521320,11676239042864283827320330581105932004318975894732196316425025314022784785386868765530378426751201479749048812940023562509330597246247610,1425322148787144018194247496658676717504612157513219359458255420203487213204229851119551918594898862626635846164100629401233373897506,4601143073355558255924246935057416069924,2497266305552110165917420495691206671010538245432106,29856974733472189069246165207655211,244591987919657471765626490882205590317,30506011848043777960063386676634414,34401264523347696187571032771797807,266529037053454400644929269568729817905,244591987919657471617944412317443072818,30506011848043777960063386676634419,24015403004544226639020414756758324,11107018054345552216776988637405097132108653365,38803245693227757678422257596473444929020726,27098388734990814663153069501424439,367550365178822037176870511019734180664,24309140885626566414948164072607541318466511673,169727529868662879356172663822949105074516187081499725636411,572763808951891156921604470799704894,588906808039405013544253423753641416508098711323483737281230815335596277582227211168620626404479393483888100469673339861967681,20721706229928632769135362788909023146341698472265556802,37572784662474171685115251878290853731345219,8369199392273023790761222980,8690643625126546086473614837816727915701732173315048761755911840822932363088431828680511532144014382901586855697949509,294861819739838949280120990842162060450134336326,8424813521750158885031617352,2945653000470262980729182219026523562550089,3005542697048348150298736149934514767766346,1071090440465557953833950426054656960484257689172775294399839029018651913604234064321275174866781288850245774582604,8663554745866520402525688642139458066326178715678047523880702919802457318685818190448459570697084346395035056044352333,307796251955655624590785868737170799366794748750,37572784662474458887204366086505833429836626,38312214258677607993025849657743033727034195,1860289493629721347230722689590757490571896389259014579368385190849807591942497131,169727544830420426804640894031068116566354643541906482635663,570911811031785120832593610996786143,173989520115618166734581137880812042569505715676330385217079502409719645749182920924293372863541453473707102137319020702436795384,68560266232704719419555097453567]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 293625702214543165973967939608433449487173830650097031612863546933928819489576419916759908366560208953280428123258030159858851963840834195581979767500263245304159414559143245031637109329316083139308097775571973402888863735829650776812866680972694539024712299602200619486785080806724792496445271389121789942305290980190255850542983119547653274684253416823489654906300740782250064679652017146184329586199827413381569204978781061401262716391784736849964660391238326347940919094735164714419239907239380662021501870375218348332492661591880737049474285665180427482864825044039248308414212621686520220920721189553232981871487640512945066673318867187004634915714760495902048911458036738233976660920603983988203603567445064746385526264067431779606386783637110064635166761910475486069051922351818364638110276110823601516897338612229998575537066335785883013178427007640308383606884344040332239555898878753669544122026373529425135556766854968827060626877106484946845270603181293725406901826602937051071764768977108678137568666228508846422296556910430713822621546231067085666435633773808860313564869757475166622121172616239470850267838760969348748061522067464182003886320274592327373479970791016751357395318953882618429412720467628682291065592388428278991168742907182780644572567449608587280166451882661010018906567700128263180916356798154487588412088140233918157069962814103696503302941274838830276286188980744794329405335460132368742331012268704311457620929378385686741914970463448881092880151213537871280316486041934013412691208179151489179670520216631823749558784993964310589102956129950136071959386918020534202192070961126482045103511896038096189572340100178015475919444730567255081231970936884566918020316021584496003975048718414084711644179076421183461382956053985571796936733815786958817926366223639213716676592169296908430082171308486110379703047898182886979650997280602505236120759724545136658354796176750791753739553893624350909711051329722120569775943820934611329624897654027468369846926503450121184978251734752131816872019162986695057484636416513735848385221792974996753167657563456572340894715939634088140047027432802750599162474840628080496015912791035628028332840702019316202888253587680591286166263418269799710365086078092119975922920471472570571438240494091225092420691086353628954365692946241957085267993666406834163372123410228324652052568274568179771791439559151585738892131774333083610588301365675464945047610698487352978779057308027641966942496084537555972429136941670780938821645282785971250695936511252619638260263874724237534336301264180957260236227729866653962030254480628010691981979707065189119464334950103339991851113226946238229964607470029279634076333558195122869092678265229528869473621253546982415714632434832381435209736140147876178440094765823171094403694659802555858379327688492974115753900369292648047508824535746166457368904706963438802626906774226496820257676996311108135706797581178853602513301010123182816503984016698995132871348219935382927527061052908613219134084455681882195201599688513543346590631413076698565451355876534297053324005039148617516028303597678131120848860673280218338429720)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [34401264547526950503678560564978923,316485093418338085545615196206822805525063285153713316523389367406713307824898381531580310508287949410458259639346681,4199373111055454801342875608571,8523185098791835952829443009601334282279655651854157989215310955268720134548918922259313462531902912544804539904140796,8577362857311878361746326689739031751261640293351047978383739858699558001984727586850008078632369671550913653390812669,29856974738309073029397391865193982,8424816769926512462089266687]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 55214969020038979184940843853702823045772464298424394619583983295464264641488257172651761202745534173526247148650054363400870903368400026394633701334754876189342104471676633280412978079685404043396615568232196468983799444503701336225768110835195045427460658232898177675123911725807473357160089258420956298656242074734729631436291206668217061826984943420662800580571974254758981625203664219426150505629585222743576575740102407888384783236017476755952070011471088078196355717428641319317680043843137452030173734383907080062901568584179674555571669096984169232385153709751510494600019565240593643387183365127112808759978624527234034838264397044145362526877668430876273938800013635150166056343562863160321927334371157446862322026461280945860042411940564626266963018590046927378504994694293874682664341790662221506288272562944067423860308287554670457579621449132879205715537776264162162875890259608300249223061588576115708465783354886376920146146742052722575042406316169062140095647979179499576667563339339503037655071641428973890852622188450630570890096347153407261062320996149335913795780467075958378389752163222034998613173127705863395202359742680676718072624688079110452585903149868154477001529445528737147060150333543283727596818270256723686171563426790710937237256290890372587487534257228495981872228001061295094178674453397410026219342547208862384024534133755967020494199883770913647150066396978450917513268087649158787371615353965698806899965561271416986951849041037550088022124234672895643070955385028385638434924221198837200082047578460795237486211383818512799992323411413336091040604726428203455166775718785984199006194150965745303850536719850806911841976240066669724817120676760897207918681691764736077679407047315421669402040209214279951394583594127282949121242417842975955885448626500920606748893790806969870610359033420532943146181695220800311001954463982564146857909603100671764880001608748980996926117263939969247036228011744030994904016147777024591124550398513962108254947610744220564561522091236399698935287164756125911191543381360800629390251728396573288492666498061382952641994999333120685170277032885531091258319899950163095905309605336481412085399669600456026574063874417710327462963256761980830012473328667040192991747212704300105266085924234254663644903686877777264049808375440947123146781041672081385736965901282422626377896114529485944556563821618359466355413060038884883222763264355876895758732523245308086952866538179664975648118971266377600401638507266197540215059272072635260934246952781707441566369536993556158246153890880205214108914799323676858093111261928195674502790126168342153825836237133102276169894755448317713779812632833650034459615336512797513078159533940904217212371626082014952848819694005572953394425107440777573015263806523343182573345824474881496617692539349553530585208313378202)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2521466940747445184735869475533181681845990113256972,21238955092238545688869697384602025511757549829969358574453058588192126512792779860700396248201666945316731266662095795627535,1038482426398829167846928,547040583436076213825591838753269265,36347989610424589054654002088650258,4199335635830786269336103495187,69691383182590831029883487757844,291121621600943313329644225852143150613,38803245693227757678421519726710496546956822,24015393121575798863379501210183191,136262178536884356192017247419265721880,30506011848043778122192973261973017,29856974733472189069246165207655962,30506011840787566585062228598957595,29856974740725743986883362721015325,1050918240397635589228058185174552110179870,32453915548341516769867291525785119,160191122384615196248673521439095399968,126764632968600561185,69017936546041208619382311560738,4536115777825355249546074105380,2923821084786264716932543426334345320834602,4199373110760162767775937898028,2414777276490107186611075852251546888162509640181293,8533844848983805534306936369,93025709043655674522577036281909196762384581065792955616323770612819508,71879662701204279217014608219776624610040914954780966670839559354116492674949205433121557167814777404799793579648895526455,583287600305674964721934190460553186610275753931447964239724608863394418176055445723990382728449059809000345622787292720637501,71879662700903372198596710837453284908577281148148457344260680267589910937441434914888595418544974943557519722086806955586,71879662700903225407960857724844030527791423403650049734438759823871890522759674350471971906245023462435378859387794859591,173989520246751739699170450083494089534789073377557160278731745895015227047951217283019627519166109338511203152793179465374082635,70296017267857977030041431260608777215359328350867541974382069994290876019398278675166737891424229751318695214563387876946,1425322149861400342225984953132952294354089985395218887341162614164128490351584918994874649074548616882597064861147343930018855233110,4823762508591078758699046946709194149690644219616917911084834661695681095560222260928247942233140581722733576190774120634602595928,588838196847034142652146343061026388802325687378156937115315626666053211414306652041341386450837871086819012556875600761038426,4762839590477086539975267318148224249449776379375959052505499616875408390971206635672304952737685374121492134287987210252638594651,4671455213351532425961512790802806161720205344459334251513812818641938480724235853361070553725934606921944354725361321964516517470,4333296491816156267204589899934207157862,20048215946388274338648953699853770655757282724777404012,69691375927707477293315879183985,21238955111941954098423771583736846686565380789525506621775127938210665444131833540338602229548787793632846800994734478304885,71887843543342032521951158961817123960635264914655171791724521402343405599864051815013939273921638801921991476275436430966,588838196845801326891256040332777349701382339477478047715820037489647085889142930618173571508873705818069128519607153563117179,71887704405007651503946440601456770328499015726825872960615975209932321857159046215488967717293926239563634877870345660036,35498353562520027586880086553607694312384133,5659075006994807864636211770938669909159824089407962237171780759963881426409061120799981039368079392553694301026521294475,737268005475826293978226111808076953427537776096138680070784689812,71879662700903225407960857724844030527791423403650049734438759020304719836075994857704932459555742145786924791125122328233,11280538137644085665926741493128881300747168591691749172906,2967427747260402916223941404964564476470960,588838196845802529345058420535390029115447895618036064065285078549420888022120355109194430188396759231956301521183105913824949,588838196845802529601936989955625540757379999243853362741592256008025483298656413993402944211025637515736209860970098450343608,329669233399483757972621903179025917627,2967430405716394486055687212578685037160125,24309140885626566414948165253199162035877815998,4823762508560804470795064920716479414973567110545021646378559488772975043829064488788046407749421134667419175906429111832846378690,1631361387635002802742304345586505555779840617553241795,560908582164411219236296927725274531793194763173936258613405450388592573080461717888733268733391862297919060826584409803171601,560974005893323295350210294188207332443882804460320274016644042555081919069386447636487830279768750605088704277208752560645906,368943354017554176648773764804313430558150406754404929452313908330492637246136664057869059685736037177081195624368052893630179091,4580747757537991202111882463059470193431815170077960171769074586862933514564718593389964389489759904640817211860570391279225120532,375035645825925107736714616283143448461208984312603745169241231627741561018170509420994003449148453242236596234390668163762202389,25440780672496267894085932880556514950274843199571345416379695481872342072807355723864938139741346277155986148771523363331388997682439958,564775319799793295441864087451818141205259349797282968767235101002224428054709801953844664769048983505884050862275009315972887,2592645885283025596785851731518801942353216531978681466608035762732733416646553267922232255700774335876383194973386942232,70285930354271461512782595110873421636603558109638263347613586448689848744969540756677977841008905136900063409170152531737,371651039265719034910080809906015660737287552335826625326503829795936603367040595330369034691697110983816929228822548569244411674,5578379698304591971209464296813575788087020783382049002395822655071986188221034833467804622078075085321322326902372935451,560971746424679969305194345258931829810979503581444821406861069369711516724077118571284483425914517980385006125262305532946205,4626633635560179761584509775149356829723616086754538784030615291750538649284648496108019514327740772200761541892782486295123437342,310487140356222560425637281091719212235594886202995065380910464854474375168114941808834218651727754010921287122603961907389562179501008671,2592645887687988288074752839185657979171955756682835847619421193394084536491665794312816623628205229249339388580098844448,71879662700903225407960858091999402859612409793600725113303449949821315643824141748250099914715295309217220627018442450746,4823762508560787231064189718379907465901402853561968291222128776824270474161328313773768448557531011442410462663573368130454529865,39516262470129968996877842172968201960664292176379644241688060215857228393500254213174896470742740177814320236112725188545842797193051,334986307780572511162164447979157333852,233962301564917945138891001122389862238,71879662700903225407960857724844030527791423403650049734438759020304683916019414138120124889806798924607226026091308230604,2836760639152245844197414801101910550423501,2510022013850457812279067105581401993972742389665568678068886108231219531441464573691958293835833963901523396131185780328745265819133671483347,570245997723573631058304554464709529988583843834273488966020834457701835279335015351566846711073174662999950007111448380155869,4671455213381805481500525659738443702114179780661947518161651579264455791646005484776932812748752553692055252097392809676340570086,244591987919657472651088220817162938343,69610107143990921760046942683680362547434551249300963008547465143762428058428189915990072727114351881608083782806687295464,69610107143991196979880861492261755845941987499733858596346165337497276569088916346735203345291320283834456997889073850345,570245997723576637192810504971241228523747734185668529839683437110551157515614892477310864056763081942918377572317628844845039,362233777308130038105880238570134939633,317875807602671001690005290620225955918811473911,762068185670480891868164426596061123648048096508855248203719225346335025148,294727530660032748601333606231212871452029200382,290802512384164065991721669342482283170977916927]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 187855068972700564263225780219729560989235319473493580277388235900180879144930099113676983637761654602730186436635209875641075482099110808335692398068705730651181082672367696525347301205170553258573726895815893740717030209973645261204443114133926342443487289442786079668172496515961875414320329668759308557896553018277978971346938298222232783536827116910244197267111308079381938019735852048284579016389113852336678838998200696116710802667878788519644791132390351739497688360330428886369668524462911980306007814807049139042266494172231797318590484581179270066242472483872962276515948946765458095334176288706325248339109939971359239354575864253618252724243640500615547800638606039351366334431942970849989433295890835490704296048669794451420501654336680128599178917976238354398522592620954460443020914708648868582026496385337048545385155551832018200569498171915793077962761079511767460450520382129687248896933113854330382925518486789645052278789658004048365805875399151343679080041358027214312969614328292557799887841099858778876772882296420815757412260084998960889036783629736986667831338511770320439491880533347626870451733934638223661058976425193678406062788154129406713336282943240921552564268656150755507802940244756927923652651926898920363974107573593963293815749924301721863131545721856511303501187442493054896636850197091310877187178895841784844735079796544839542475232721516780615687624513506263348395875301745879553800768450377438752951319549992777630149716500537473511318521268191021772757576587405130285426792445858150161291842074453844393066709814187872174100092107406639309002262019400155934262838737211271709089845496883747700717129338610814059644008806997600995404477187052046413290760227127397747359628994126205551152633390404518933082355427738302384198687586738321189871266166684255659941993428111956994939962134673884878583316436802517484632168553161057520539400356307375379488864261979519578285995285060485049716676241991757992105155033071128668416326165577644516568378939984519871423576197342225148139958756340248901059852157206092509585003666155210128744501939898936088086227157879206794460042899029934799643526969410633313200480498336577493719413195041130812012167379659795844027649246242455867900473710358652507129985884225667006099734278161582520760271337022806892631124208841664693579642505207292850340691149640157097091052552252863562656742103921011448742576251190602256531450154345718258634260644776322893496561072558784326015149795715665562545326014134280542545383445031820638385120713263407261557125011699057106156140573706365698226081577180934476414608361093799090946358387064407005026266877961451068781776438885129265407259270953668459158542070084300621381854201795272695782024296343858753143960962996116436345534004212816040378920632565247457665364138354291866767317886192125387773710755214099322143000097222691828768216828462841862536748368749155119396643343602969819382870706637499685579754108045038731571912539382638963346494285789772846318194838917737735282122951151547252031141786905843808324220601425503865642267276562563086112317469332288160419873653634553436828011009558709195969529398281327757290565468317489182027723345173)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [19515430274067344675465523770078930701106212516487342080,68470285908741603910680776943058806399203097417328176355908170655192837451014022522982799847475182034551229659910500362243,588838196849496918786504754236962176475908718214955799692972981164023301504178091744567459797745654652940844826696756880320517,8690643625126512489481628930026944640951244543753636137554091202236764452077782067357824094115163804018232708862945287,364227619351339521777240319004015732745,244588337076025294740854818156374829066,2003697565037893440706377970174856447567883,173989520256838653285447436762931482935237133600088463135006045110925637224928172486402682892015436234004569304131573265694042393,233962301564954213651349196349211912528,2592645888439521914562379472110294754205393708502657209405973265411889313113196710976000161491939612271498054617379481997,373681803201869767936589956375292349355276740501232180088995651778226700395688184495596237218684157369491115532054478284294040063]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 20455740282768519326939609784701365686328518442120315345506201896462381452679279247634831117581098086733274366993021453367214163677721305589927793527249400008477686108283243859053582750868873210561830128893963566883912767713920028993198752783319754351562279860929557694745640043918576181308923520690141326653248693375565823003914261977423410759901371785998716816724995176502433131833803283563194949455458120806106864861130164647766527455794967207884857917568475146055269903707575548400327383654010449731445776947742213020149064930446865875177921397051071031147062432890276364846428928293053650883798327083428244542923205446316421622404259411901138721184549248290633510220275792268721542127163964425425512045093687328976609711879283033705453536850763267248691875551464252053176100450633413483067936178589271749527370839397259950420463688505151535788773422809318025791979832728589119036539095815304430282920204951262907705834146525563693401975084705747232687525230818531431151290226814851419182822973481461552701920714638515480920248002974973693800547582955815916821433831639516523545643182290152602067587332768758976331474064167000557437606078961002003986286722971227217327236393495569044461450178247495309069750249587033107111069481893805527933025355296157229566714487827210659824797413450867213599904820440011811443416547758251000274426386188020051266783944450526210138447436284046873951094775704194787607004500898367761871458090692399120309894884385307833299071532540170507994746775338341301482727332216141217729079533039533424493081379038668448564684099108403505147312531082701265524492005526343863159957808477837462055707904631452851358486471416163711739092673477311130503770912525878769750329835988397007484745242342337738844462405588613504088207597213905186723078437686498827151898851839665927536373685725248792430055079525948855585783553141672209099179612407236117264606291240571454144715365019524493268881654848930137956270805159002519981088036147266560654446025989579524554267976995297658139027275796855129301118839145058392318537805152313249194297786479043584997689305977892191011450280810136857301946859333645247765322191197347798575994588987410401362021364718459100991438979264940110148946276950267393681773696707627962440582751919584950952357720436924491024383966867083608375061683786493369521777617743755763690082284534317738196128990271345269812093891202512496615329579304492984461658436560709428660110724507017860410577012230441890268426059528884669175660108164926428732601513267959767354403613256212061707879364785247229495852586107697872925907404811743616225994948867661424403080061092713483809593955674313871799027266298121898374813628908318417807204578192136835927996620762406255476104647471005242223604193538065434525232529504583062801396655201669288370108596117352092618405473159960)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [69691372300930018442830211557932,587020292931629195391215355912572793659393503015887165779031400290639204468236292877625040271670857295926004577452596561816109,71879662700903225407960857925125415678291309606489654318807190996485024834710644096137474303604379232604677656474529409582,588838196849496768039420998011793828808584663240974420819719715437295422430865967497090779556700757745013454150846151661824559,8589247504806682855256205872,587020292932860959005028575963936268442797574500005163762282837542534923524788669375414568450077139105280539823067196479875633,69691377136633296910143003404850,21238955109477374668633723588984620899271696748967018652656426766698055033853264830392722617846039706951519657381247947221556,38313243082525767351176026633343068502338101,173989768263812554190131352266060630272184099929069615022273233289137936956365205093621771329221395921163368095249889676635515446,38313243082525767351178093281168873294506551,8774372888330600490358228542453201246342885126316035970561469647719294402926911245163010848364740895703278409071307320,21238985383766180546098026671085557819366314166711215489571007253241531954182999670682467264567014526680493380276569164065337,316485093418338085545147916445166252728664127438803889966801240567948929868518978827217370504241043106628103993141987,570911791224741243513593725497486053,173989768263812551033635034489532889656248845653698277290565731893035047306848835634790596322760006733231538213927346326630148838,21238955102089498506809755455539150140340758107475856446122411229714682753937359032852113887170249314491112563608472661371624,8358189197844434071128024529181982899470884243659083931293277476638441174630774352824016222589572328298926785194732282,11196297258387998780161905753198096955075472220,2592645887687988288074752839185657979171955756682835847619421193394015693918540959461757557257844961453981515533594504066,304228858860130068411791258286711302760766135667838898789186052465845036120147136933608085842479561431061851059215557961906816662160649143,173989520277012480458001410118524192074765611489245522032216703272303942750731810217099783293035977308798883224869721530393799611,372865978731168347113914422830627040189,1366739494156714568176658648954740709043141,170692936062177425844618924551248579479297743512537814069098280889472500342669869922371411580097058404907840660441770720738057488604324944148883942399]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 22546890186981660291290874287380693392262137974651361173451682982036169483130736562626132287542380091583696450663809229702814066340835609127949960393662951274156968877494843576726723851317529490162001839131746766697116488750768837032086924256324914815633954540610513808298373932734779300091306913899345988475466435238102550958925159209448774201552511919065785369920269922566656021949005125118257790429956345559187733642404930731637436089649775038666834112695299038978726782467930365701501373087001415885662047807304819873460250181606400240074123152521361975020232585695576934871143289662762640098603523513758681833577114092457659637683674984983162700513714480645689085798067404135239848520860866686981955717288248887219061402032194915164886222083429483252715905727983237638734783067640004052705155076090234765271225136015217353483730258058356980973840667694498185685367692568222066933207572894575583643245499547361187106061369678342489502216499299664958852380521589806211847297871584048326316472120640695192954075530582776270750750107037045629107798684105149703833337248195406360737175425110074671805612922680909626676777794524645539197577054809679993201429148670726542962847226703585995578346078013091625379102981260538725922463190305868268211160545481276786283441595970410363883405855381047529590065057221728044622827352856439187702632015849435833316177958601587906282984122973394382109923103899124307947370485831305938396388716900325000489678423590765740128157453235913996016894493133736798652521048433977452418831120992799267772404273845825726770867714483162668782747896943636150878342284034546500484423236096638196209581454364377809185486364755875482419885836664445638853141715707988404684656098711399552862407861471779671845096183275089914403447354381345878170711198180862027218931668325260553586439444507091806055989949423599142311435989618756218444361501336152450462046489608978001468387046987356545500596578148692711699175619471228224109848905448996169172915323355083592798590886760187011921103143101476739565503085566116020533837319023402139668470641076567965572055043729397334953011960770623409916354719789265512176306306782317851951321915270973810957416369795470524340346822108867426221306852825217873186700872507194159290288283163203510760456588632323803659623113802700341444982821159830342616780074444609306001093326911152743461307775898077674137375293607780259605438851419504695447631275088248076232175346075202240235123195003134722964984690451122155912803825408974747023003521521419325984102391280544006801009559466805432827829939549669593740795132418002601097753348044937901365854339528170408113770374685730815045916554775275937713196642313386550418202449402423716052630978376728990671844906374967229826625594906834906470808065387648343976593221277325707066940378297295639434546672735143777469347869950074067566933994023680557193853176488068551035498803629393171932283738195081655653993740295137118509394601525)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [316485093711912632821625102439655515035639130454447735305105126146727142740236816521380501354757509582819045595524442,69610107143990921760046942683680362547434551249300963008547465143762428058428189915990072727114351881608083782806687296861,66654641463211746308578958775244186188327409338472167782695471728554467243344712033360371749857212554764738240813365046622,173989520115618166283440759244164176585925507889306244500413420003213471714740834643717307231341332563081071738465493674509839714,2592648351515829365109906219305079795795100005882566196740042986893506643636539170330515874636680070790110158413633793383,71879662700903482286530278360885842227980255648321615579380160345083850341705725487186647665815762304448069008119761579411,588838196845799222542015346481922298083667340596810858744847435987262053048620277834521186769180197389252941456289662012337596,4823785645580245923238731092783426495383229850836267444957536294138312097891192573108710844903399680887109019017427698947683626461,588838196845799222542015346481922298083667340522701207424562786728847879045495900523614631058555090764060582705952499234352625,4823785562948249824457656223794012991286849872285682074422383883586832574949481982330030608459207115384011674368418454578665729530,2652199437027081164975180058499009959617047861570865981663437098515788208791485914115419439909488094428911477130231526021851293254950840282623]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 475681791037822157862855091801381011812507685708859886066371897519341569557548248004117765586260527693713620497668591502856537951031464081409569751377671509812260841452108723624891467327097057691066723497952916236871466222886616394948122871898534302166034874916761134122438013922658803848351199185643264162018643787035535196052255267403471213393684416763931897734554752736144422322368304994951160131055176854944017245967908951795381072578297732753663746290360466284152571100546689761790589921097551940021218104264034681471027343910859757658280429037782389264905288488738644075877485434082184506794175904090491100927303391057435127893948542104954826256487337670820093981167593536751213144391543575400357836196356067875656840155344830548732719604518277438116762269080752584035330223617826287805657716381411801699552259690727425469282094382358310219826486286939982481690898927876814003482106324284456806342356495051470218295648334554604103354922568859069574058907588943168174056716352989823946582819219197739973678801184109647260849226739760655083464980010109182524217897865880669136554750155416726626439715075562081399701909659940950895970141654469876766503042612504830170523047794864470703430624331708116652311207066215565450949900856206209470212886532620641794534353114712613615961742338010934662115918102987793823518529926587739361269123098150050662359085861202301563272239147022271261498129091063753011584032396907403373706266529531884208494320342657469492427483357386096116755566986768875616381758277397796578197995457222168125480574095235494213193533549044465821595212519379754647932115471493188858917320936579867382013564978938750382215315224124082623445705762916905966080551656754185420705853734520258454122090093627689920383543173457593125237804143154366576958125030313629886296549152595725831658889148091625612040887314271551176457752045556768240689134445583945779999324398931916018090191981655783828025385766039585086282203407279298129005790069183587916734427597888210433461808138289364533201009202491597345906477206059640998621596203798748913140427803034241819797579037093284351726892748022396371561266401978342341137085361315019272859975484568830868717372881033472636362551435830653918347326278488910307351474933344680088778203398069697089819732861438482028489939646330879375080919214301026133309616701138220709939070557432793807370692346464013410323585587342101887346834170321656654114139484484333136080621348185242571422584002826149165812638834868250892264964594482051367457231704729756612114705475530069469953310798729938690810571659898448590440731553848530121048602992975491298382903674766615743048076965307971232133489075246678621637882107822635410148136351442243590679019656882006909407040669318296212834387112884367100908991128808176352214559368574104574760030496791625)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [671104051466598642307460549644589743686108860361715695418240110303877392772740420103414215425618317500308705710812709,69610107143991050195969438127685012753404688166169647616186858567505357363403195583671133682263603802647057949845134356013,69610107143990921760046942683680362547434551249300963008547465143762428058428189915990072727114351881608083782806687297087,1425322148787144018192142835490974008860492787764530039884591992731644266063948621840109406744413610636152789242167557921456001232451,8151566181430924388969852490,546263715117121906719901433453178893463506930390805940318086841792392545539340333558801535049321677544725629674555445866507855,564709653984955148680270442933713690055220014473483102741913546314589837291241876672520848162260103609586319264773570224565840,45780718484609998503016920933000888864632893556478843358997862612149785880099294439537164429655709416137074025248626162380371,379097173698181015219793103800721911201195374258989399325827132764419405520621791931507512782200861575717775827950023930953182805,8153984328218058826672090710,45367558504116093128671973865480406964740140629626167596944957115103282260576599848396421173130887363107329517732986563440215,24755193895236041968161773190283774363045834335,680954553015697262110530309669625647137378795179332057085227183654938823215614722756267781989339546410510362708389472,10875190042583587910064891544333865308711349831940590474572092780132,581483949193011013681718362733525451297356893520058435500743360701993123594616391386889200222254926688026849287404721052692069,2447661063330052499917770501199983807378297463877222,564774613715842256052796603411786702004031783754745192701809676059736140597114958403257945157664320895388674145890814818102889,173989520115618166283220560973019288190978123506412358384349527599681216440668959081946905206111403519043625539453673672693362282,1425322148787144018192142835490974008860492787764530039884591992664237816976034666678564117599442580807446131770989144475680559443564,690805054564795881913600069694661550588648729996948418752214257006000253658489025409121348553060775320712019705966192,38268561107775733452260611864295655364472643928864118273760993922815760878177623654242062340634930280610783499217319505612286480985713,4671455213351521342193099096817745782142023630065719568036570548117030609977162956183711806101621131134616713519270255084672495221,4671455213351541045300583237448019571484689576233559598981190053488962834673034826513563529363160266217755104604947969745260490368,265863530837507263562868427665936133765,21238955119327876217732343392054380924307600200236953470272788430270286937204482694823907478415725821301734612447851635125902,1425322148787144018192142835490974008860492787764530039884591771821841275431606144338587783705559206239393498486780195854943478984335,2382254672127360080539965564237217208912802769645208,4474471111547520515355580900260319772792711074165675787067290326565379109198387499415592970684897287400835611496624996508103716508,581468334658167633681614846999837205287454537497507003600854980381160113600502041354332046523188918918102614178601824950529711,368879349547960068857082329375143505585,8136552912989715125558954928618675071817310710262715793786068326239558989666102543134810974905844677819389502749257407,8244908430029799943392722288894070009781279993256495772122926133101234724537719872316200207106778195831607729722601152,68942051055084090269843147226330137033532990907446998835212037116708484825922491606678080193040805296326185951150123101894,69610107143990903405333585015075758372618830421671240006364937320220157282571695765419941279834758796033590252833905684235,69610107143991160283903005651117570072807662666342805851306338644999296767667486155969185929534391163537607235878088978410,1425322148787144018192142835490974008860492787764530039884591330096588525081911072942001339004999145500984803413879848873355074711532,4671455213351513953865668431409157018324938414606997898298503955645514557382243941514908479933109382328055541542842566515418574832,4671455213351513953865668431409157018324938414606997898298503955637286230905936423924307867435009873314303620735627438677678993400,2593465279882478087445774690025918185213270226183436182826220578519391160212127315124722577644717754852306410023811686140479239511824291442687]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 377498606353292365896418543109101858212565330064189018864077270994029646272548386218915344305976353170306702865260621702397538071669366315907085787766078056588480069848496873404915828994311724847228178113199874620519651537790856949450006452430811732012261081063426267048978416789504194658601265334172246596262075273046018161157480863581094650526574011070100306522543739382580567587034141505314008009782791512419910262120671144091241652576162807944680691283599127805238999618531432226036938637154317327784446254273186107348346188525437758550215375475393207474854984712210736627264165198813803466421197446301766391026914520016752922649291018886794097153454065040405641950436971789637862095849125737049364958542565587199305160671232975902704968721971626675883764140800088148677686831286382764810336856935308736713550828261132211651625590908121546748343744808421442300561091567483500026426478119386028837056808047243799040780699437891522525258890181734789695862751988419248937226241120384581935662614576173651516058426026667910385617032087244881132516292751528352171717492888603199006071002468953021924747316494054093998987044218311838802707656766743702009972674456214052405266320458619202779249437691987834375910652877004195547742317729293887386068251359940427739831929270074322591181639433344662621647740075453861673173053875380354612838504884269573910651712589602987026070681274705642506162125887280635524549022692616829184468912576855960845015280708528828942907792220747934566853457105888614971430453337401191591314952595780491497172699808136586003023224289656107524113938364135742098889024913655488944392812165258812614439155238114495303677129842257348881846462248866389040994935272801054129843763399734171139585408429120523922657621508372664040187605285339601870208009989418540587780343343560828052491563584342653865901171037518872813036616845914568914279922226066128975313616628682437566870772071670458473743284253441627533087351568019614939225554679864212334745142451469384371218402534019580580201592393377963122988886600086160552568448074972502217441368301040648179991549497908413327482567199379798197846660890659878577030481614049760460661685192488389889954394536388070410207963867630636170238717062115264743901989575221584092149725219136394642141259003067474342086738139992033098569996361880093685782433421198933275840461505577685207551091259780888146214499367006312415470066655186548417567815937362626156355799968132531108322228581558761536403924532195061107481547463394238463814874522703480338934121916913614841080606569400928963813277811224093623796790711109509856057240327400000700237532002102303157879726878857085566168583001141023539549319184699266044013395754612219204341000507585875868076183158248369813965903195672854984417448641832507556416393100701492583441277035167305137438335912700973488469909481335913431559644296590699765753606405393280009942784541989354886739680313571015302157156970992896755368640877687004453257174094558179638297113101877908846843350342079193707228161366313245699450991696686034100379523286405019534493923293984872455057199849376727537470152323859639475701123987694681849055395901488267274027596766658555988337648776780)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [38633434255168223333147939018821068344550911601056854745738262817443851928551877764993272109597992820822750900483]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 260 s16 12288 (Replay.Compact.unpack 260 12288 35015171966468856342213514105141497089175924704212499823295088173871749875356388346736275785305643746761097675386449276943994981858444284380260883155897989061913370421133455840863125371664109135080623994453642033952938684994532179204881091620953958509638091111085914521002515099326088015240780594455485728913119818612068182765603550289629610825976703799642508357594480076205852711271251651810144173829360455751070597228788169042413775847736347096324501186763234487516570948581621651003496956210117183871307042510020998641977459708303331082423893381180797624017040628535580927857781281801925171651213659559512202281486932656034490519476289061444961380604192659981505115650956716623231693186409707228680521477496545447227357457659331663865828929928352759281011332577017758762450308607495008126785786173168544676511066591591620750245741900625929837676128300066472218471365621505912865610938783348824501801293343508247683542080736740427665300268602613910848627334294875313553899110409535827937112015784731555354492479887190293616437976997464793883790793035301448628810683154601366853178925653354081703844299945398740886398187932350257339530600420757577321968568097910075348180392291029373679763006038829476098267479462616899914169844394142467540381063611447434815938339354460782712998448300670511493886973354409193517336382589915077664922721551988630726310029898639840503470076001194946208501241940312266502984791121141839982271842551677550878167919007042244232)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 235202681505938093380504814702532188382617557830648035753302763364085951103592 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))) 12547
  rw [show get s17 12547 = 235202681505938093380504814702532188382617557830648035753302763364085951103592 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 235202681505938093380504814702532188382617557830648035753302763364085951103592)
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
    (b78 : f 78 = true)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 235202681505938093380504814702532188382617557830648035753302763364085951103592 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (235202681505938093380504814702532188382617557830648035753302763364085951103592 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=31 ∨ z.val=45 ∨ z.val=53 ∨ z.val=56 ∨ z.val=58 ∨ z.val=64 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=128 ∨ z.val=131 ∨ z.val=134 ∨ z.val=153 ∨ z.val=155 ∨ z.val=157 ∨ z.val=173 ∨ z.val=181 ∨ z.val=205 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=257 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b15,b22,b26,b28,b29,b32,b49,b51,b61,b64,b65,b67,b76,b77,b78,b86,b90,b102,b112,b113,b125,b128] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have b128 : plus l z d 128 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 128 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j11.mpr trivial)
  exact block27 (plus l z d) result b1 b2 b3 b4 b12 b13 b15 b22 b26 b28 b29 b32 b49 b51 b61 b64 b65 b67 b76 b77 b78 b86 b90 b102 b112 b113 b125 b128
