import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
namespace Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4588025) (leaf 4522433))) (.fork (leaf 4489617) (.fork (leaf 39729766433) (leaf 138003676356763)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 4407807) (leaf 1163737994057486516208356474966))) (.fork (leaf 70926889590849) (.fork (leaf 85214231748627) (leaf 16084282273381965851))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 128108474212521) (.fork (leaf 56007327) (leaf 136902151184565))) (.fork (leaf 44562194537) (.fork (leaf 68723570810925) (leaf 442166977231)))) (.fork (.fork (leaf 56628540203047) (.fork (leaf 57842559) (leaf 130303738880045))) (.fork (.fork (leaf 123709890961621) (leaf 55597677)) (.fork (leaf 42548682827) (leaf 53418339))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 7 14 5 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(monoC true 16 5 (by decide))⟩,⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(monoC true 4 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 97318524526761) (.fork (leaf 107211444477955) (leaf 139104396091565))) (.fork (leaf 86322065858587) (.fork (leaf 9328181252) (leaf 792339658304644127970357018656)))) (.fork (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 4456847) (leaf 54516201))) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4588023) (leaf 138005018271867))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(monoC true 10 5 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 130303738617901) (.fork (leaf 1198399711211152762293703704676) (leaf 1000319630567095617528907464724))) (.fork (leaf 41206341687) (.fork (leaf 141304358904001) (leaf 4522455)))) (.fork (.fork (leaf 56318661) (.fork (leaf 103915996946589) (leaf 689))) (.fork (.fork (leaf 113811198713999) (leaf 124806583574659)) (.fork (leaf 475457037097) (leaf 54225993848))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 20 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(incC true 29 59 11 (by decide +kernel)),(carry (missingC h 59 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 135804115935383) (.fork (leaf 55794309) (leaf 4407735))) (.fork (leaf 43219853397) (.fork (leaf 1183547452574598831010953281630) (leaf 440421933773)))) (.fork (.fork (leaf 106113677893777) (.fork (leaf 1074605100974805312646807699506) (leaf 38118957065))) (.fork (leaf 99509627953189) (.fork (leaf 4473219) (leaf 34636831121435))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(incC true 6 13 3 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bothC h 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4538825) (.fork (leaf 120409073868827) (leaf 56728311))) (.fork (leaf 125909316427875) (.fork (leaf 54860307) (leaf 123709085524113)))) (.fork (.fork (leaf 137997098901563) (.fork (leaf 1247920940039696207939779362936) (leaf 139105066770555))) (.fork (.fork (leaf 124807926014083) (leaf 85222285795459)) (.fork (leaf 452503003883) (leaf 123709890928797))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(monoC true 22 8 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (.fork (leaf 467537224469) (leaf 70926621089857))) (.fork (leaf 85218258280467) (.fork (leaf 460020114175) (leaf 673)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 54139323) (leaf 1143928535577249675705230409806))) (.fork (leaf 44535523155985) (.fork (leaf 140204444672183) (leaf 4506029))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),⟨(incC true 19 38 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4538837) (.fork (leaf 455724622579) (leaf 25840603766799))) (.fork (leaf 42817151055) (.fork (leaf 53598585) (leaf 4506097)))) (.fork (.fork (leaf 470893077275) (.fork (leaf 132503030833321) (leaf 67626072629275))) (.fork (.fork (leaf 99509627953203) (leaf 107213323526147)) (.fork (leaf 4424173) (leaf 141304358510783))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4563499) (.fork (leaf 54696447) (leaf 4489723))) (.fork (leaf 51809779796) (.fork (leaf 55450203) (leaf 42334217805837)))) (.fork (.fork (leaf 132507057856721) (.fork (leaf 57285435) (leaf 141304224686273))) (.fork (leaf 62125695672337) (.fork (leaf 56367819) (leaf 54352341))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)) (by decide +kernel)),⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),⟨(monoC true 20 8 (by decide)),(monoC true 9 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4587983) (.fork (leaf 62127843418129) (leaf 1242968575382764907675556429942))) (.fork (leaf 476933612333) (.fork (leaf 140204578889951) (leaf 96214717030447)))) (.fork (.fork (leaf 70927023808577) (.fork (leaf 128108608430249) (leaf 106115288719541))) (.fork (.fork (leaf 43756789853) (leaf 4407775)) (.fork (leaf 94018647187587) (leaf 139104664330421))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 30 61 11 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123708011454609) (.fork (leaf 4571523) (leaf 4538779))) (.fork (leaf 48453926946) (.fork (leaf 129207851573347) (leaf 450892194535)))) (.fork (.fork (leaf 137996964618299) (.fork (leaf 1049843277505555235159850156072) (leaf 4571561))) (.fork (leaf 841863304062557166928214507540) (.fork (leaf 139105067229307) (leaf 4571585))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(incC true 13 26 4 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 49796268086) (.fork (leaf 4506083) (leaf 4538769))) (.fork (leaf 55220799) (.fork (leaf 134702591025205) (leaf 138003407790235)))) (.fork (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 70926889525313) (leaf 85216110829595))) (.fork (.fork (leaf 136905372803241) (leaf 136901614280873)) (.fork (leaf 44964896879) (leaf 4424109))))) :=
  ⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 14 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440533) (.fork (leaf 48930482233353) (leaf 55614063))) (.fork (leaf 53565813) (.fork (leaf 4424177) (leaf 57465681)))) (.fork (.fork (leaf 132503030849709) (.fork (leaf 67626206978075) (leaf 107211712913411))) (.fork (leaf 703197093815532109814848192524) (.fork (leaf 1129066605497276867736515969096) (leaf 120407060602907))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)) (by decide +kernel)),(monoC true 16 6 (by decide))⟩⟩,⟨(monoC true 5 2 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(monoC true 26 9 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56548065) (.fork (leaf 792339658304644129070137147440) (leaf 4489697))) (.fork (leaf 54663675) (.fork (leaf 123709085573265) (leaf 58384665)))) (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 51407077454) (leaf 4473237))) (.fork (.fork (leaf 453979579121) (leaf 42334217707533)) (.fork (leaf 623) (leaf 92918464454791))))) :=
  ⟨⟨⟨(monoC true 21 8 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 11 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(endC h 11 true (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53205321) (.fork (leaf 822053845287203943693542834188) (leaf 141304224751841))) (.fork (leaf 16516610251866202171) (.fork (leaf 461496689413) (leaf 106115691372719)))) (.fork (.fork (leaf 42686259806) (.fork (leaf 70927023349823) (leaf 1242966761957119472988094644342))) (.fork (.fork (leaf 100617059377319) (leaf 58203051)) (.fork (leaf 4522423) (leaf 647))))) :=
  ⟨⟨⟨(monoC true 3 2 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel)),⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(monoC true 30 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136905641205941) (.fork (leaf 57662313) (leaf 575))) (.fork (leaf 4530727) (.fork (leaf 1134023806189555049689116655690) (leaf 140203907735727)))) (.fork (.fork (leaf 4440475) (.fork (leaf 464852542219) (leaf 99515801968661))) (.fork (.fork (leaf 48051224604) (leaf 127008828317795)) (.fork (leaf 990414902064898750246514917392) (leaf 137997233119323))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),⟨(monoC true 27 10 (by decide)),(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),⟨(incC true 22 44 9 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1049843277800734667185862017064) (leaf 58384725))) (.fork (leaf 140204578660475) (.fork (leaf 50601672770) (leaf 1079557465668652625655670014100)))) (.fork (.fork (leaf 4972718) (.fork (leaf 139103322218653) (leaf 911196409186092210184164016208))) (.fork (leaf 4571549) (.fork (leaf 57105189) (leaf 131403384741935))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 41 true (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66526426865689) (.fork (leaf 141304358969569) (leaf 35737416622125))) (.fork (leaf 85218258542619) (.fork (leaf 68727060930605) (leaf 56187573)))) (.fork (.fork (leaf 138001260109979) (.fork (leaf 45636067449) (leaf 69823216672815))) (.fork (.fork (leaf 443643552467) (leaf 1143928535577249675705230868558)) (.fork (leaf 136905775308983) (leaf 124805644050563))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(monoC true 19 8 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58022805) (.fork (leaf 693292364427837485998026178580) (leaf 53823291506))) (.fork (leaf 1005271995260933923337441165334) (.fork (leaf 641) (leaf 128106594902153)))) (.fork (.fork (leaf 69827109511271) (.fork (leaf 4588017) (leaf 88521223381137))) (.fork (leaf 132503030833297) (.fork (leaf 4432411) (leaf 4456905))))) :=
  ⟨⟨⟨(monoC true 29 10 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (missingC h 56 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506093) (.fork (leaf 120406926319643) (leaf 464449839883))) (.fork (leaf 129207986053219) (.fork (leaf 137997098901619) (leaf 4588027)))) (.fork (.fork (leaf 52212482138) (.fork (leaf 95117218521101) (leaf 110511187435657))) (.fork (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072)) (.fork (leaf 4506031) (leaf 16516663028424859803))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 6 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 931005867408065628105368862776) (leaf 4473335))) (.fork (leaf 58399683) (.fork (leaf 96218744217647) (leaf 140204578824383)))) (.fork (.fork (leaf 70926621089897) (.fork (leaf 132506789388457) (leaf 458543538941))) (.fork (leaf 136901614297269) (.fork (leaf 655) (leaf 53959077))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 31 11 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(incC true 18 37 6 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(monoC true 7 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4424181) (.fork (leaf 583) (leaf 101716972740661))) (.fork (leaf 56908557) (.fork (leaf 4424129) (leaf 133605897822307)))) (.fork (.fork (leaf 55073325) (.fork (leaf 4497955) (leaf 58384761))) (.fork (.fork (leaf 4555177) (leaf 140204713140347)) (.fork (leaf 4555201) (leaf 4506001))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 23 8 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 13 6 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(endC h 59 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 101716973494325) (.fork (leaf 593) (leaf 138003407855771))) (.fork (leaf 121506572230797) (.fork (leaf 105015105871919) (leaf 4432411)))) (.fork (.fork (leaf 16079778123998781467) (.fork (leaf 136905372803273) (leaf 458812007165))) (.fork (leaf 101716973658265) (.fork (leaf 665) (leaf 35738356211759))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(incC true 18 37 8 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440461) (.fork (leaf 141302345244833) (leaf 473846227747))) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 31338296188937) (leaf 52883652708)))) (.fork (.fork (leaf 455456154355) (.fork (leaf 635) (leaf 35737953558581))) (.fork (.fork (leaf 68727329169461) (leaf 1228113899115955198964373258352)) (.fork (leaf 57449295) (leaf 106114751783085))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(incC true 28 56 10 (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 28] (by decide)) (by decide +kernel)),(carry (missingC h 49 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 16 32 5 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123709622493385) (.fork (leaf 1129071441495703231432567619656) (leaf 69826572574767))) (.fork (leaf 16516663028425121947) (.fork (leaf 86322065793051) (leaf 56531679)))) (.fork (.fork (leaf 80814775779332) (.fork (leaf 792339658304644129070137081888) (leaf 4424161))) (.fork (leaf 54532587) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(monoC true 21 7 (by decide))⟩⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 10 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55401045) (.fork (leaf 4522421) (leaf 615))) (.fork (leaf 767577834835439090877182820374) (.fork (leaf 434515632827) (leaf 35736342732817)))) (.fork (.fork (leaf 132507192074449) (.fork (leaf 141304358772929) (leaf 68726792233005))) (.fork (.fork (leaf 16516627844052246619) (leaf 139100905971885)) (.fork (leaf 124801482793059) (leaf 5014110))))) :=
  ⟨⟨⟨(monoC true 15 4 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54303183) (.fork (leaf 4407759) (leaf 99517413531813))) (.fork (leaf 58186665) (.fork (leaf 105015105904807) (leaf 141304358985975)))) (.fork (.fork (leaf 54494462076) (.fork (leaf 4407703) (leaf 645))) (.fork (leaf 53778831) (.fork (leaf 66528440279095) (leaf 138005018599603))))) :=
  ⟨⟨⟨(monoC true 9 3 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 30 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(monoC true 6 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123705863938193) (.fork (leaf 57645927) (leaf 68725718556749))) (.fork (leaf 569) (.fork (leaf 99509627953173) (leaf 4497955)))) (.fork (.fork (leaf 4587977) (.fork (leaf 132507192058031) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 464718308107) (leaf 129208120270947)) (.fork (leaf 54876693) (leaf 132505178546321))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel)),⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997233119347) (.fork (leaf 58384717) (leaf 140204578857083))) (.fork (leaf 124808194449539) (.fork (leaf 98416693764227) (leaf 55253571)))) (.fork (.fork (leaf 134702322458677) (.fork (leaf 35736342749201) (leaf 911196408632676376074215096368))) (.fork (leaf 4522397) (.fork (leaf 57088803) (leaf 105015105675311))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123710025179351) (.fork (leaf 56171187) (leaf 45501833335))) (.fork (leaf 443509318355) (.fork (leaf 1143928535060736335292688089166) (leaf 58006419)))) (.fork (.fork (leaf 4555181) (.fork (leaf 4440573) (leaf 1084509830362490931464203714614))) (.fork (.fork (leaf 639) (leaf 35737953542169)) (.fork (leaf 4530727) (leaf 106114751766673))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel)),⟨(monoC true 19 7 (by decide)),(carry (bothC h 58 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 8 16 4 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(monoC true 29 9 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136904298930377) (.fork (leaf 955748349207967563039883952259) (leaf 46843117578))) (.fork (leaf 4588001) (.fork (leaf 58384685) (leaf 130304007577645)))) (.fork (.fork (leaf 4522491) (.fork (leaf 51944013910) (leaf 454248047345))) (.fork (.fork (leaf 4424157) (leaf 110512261111943)) (.fork (leaf 436126442177) (leaf 4456879))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),(carry (missingC h 4 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(incC true 15 31 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 3 7 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304224555201) (.fork (leaf 123709622509769) (leaf 138004616012003))) (.fork (leaf 461765157637) (.fork (leaf 140200686117039) (leaf 124802288115811)))) (.fork (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 985462536780692576485103419406) (leaf 931005867666333555936184696888))) (.fork (.fork (leaf 4407799) (leaf 58383297)) (.fork (leaf 85214231765019) (leaf 136905372803301))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 20 41 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55958169) (.fork (leaf 101717107974313) (leaf 653))) (.fork (leaf 67624193450011) (.fork (leaf 53942691) (leaf 134705544077493)))) (.fork (.fork (leaf 99513654485013) (.fork (leaf 4596271) (leaf 4571547))) (.fork (leaf 56892171) (.fork (leaf 30238650343447) (leaf 1109271653573455062324326301760))))) :=
  ⟨⟨⟨(monoC true 18 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel)),⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 23 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 129207851311203) (.fork (leaf 990414901474535384244131266576) (leaf 55056939))) (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 139105067163771) (leaf 95115071070253)))) (.fork (.fork (leaf 4596271) (.fork (leaf 4555235) (leaf 4571537))) (.fork (.fork (leaf 452368769771) (leaf 18144022437905)) (.fork (leaf 911196409186092209084383756336) (leaf 4424093))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 14 28 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 96218475782191) (.fork (leaf 85218258313243) (leaf 132506789159081))) (.fork (leaf 56138415) (.fork (leaf 671) (leaf 4505997)))) (.fork (.fork (leaf 54122937) (.fork (leaf 473980461859) (leaf 4440493))) (.fork (leaf 455590388467) (.fork (leaf 5218380) (leaf 53582199))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 19 5 (by decide)),⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 8 3 (by decide)),⟨(incC true 28 56 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 16 32 6 (by decide +kernel)),⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4456945) (.fork (leaf 470758843163) (leaf 106114751766697))) (.fork (leaf 1267728283084220674327277207680) (.fork (leaf 136903762026697) (leaf 89620063739907)))) (.fork (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 125909315919971) (leaf 46440415236))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4522465)) (.fork (leaf 54680061) (leaf 58384669))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),⟨(incC true 26 52 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 4 (by decide)),(endC h 13 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407803) (.fork (leaf 55433817) (leaf 41877512257))) (.fork (leaf 110510650499207) (.fork (leaf 35736342700049) (leaf 57269049)))) (.fork (.fork (leaf 1064700371882249584611865968782) (.fork (leaf 141304224751809) (leaf 35737416605713))) (.fork (leaf 16512106102483017787) (.fork (leaf 56351433) (leaf 54335955))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),⟨(monoC true 15 6 (by decide)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel)),⟨(monoC true 20 7 (by decide)),(monoC true 9 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506063) (.fork (leaf 96218610196615) (leaf 476799378221))) (.fork (leaf 141304358985919) (.fork (leaf 70927023808625) (leaf 4522391)))) (.fork (.fork (leaf 55827081) (.fork (leaf 43488321625) (leaf 85221614641283))) (.fork (.fork (leaf 440690401997) (leaf 472369652513)) (.fork (leaf 68725718491165) (leaf 38655893521))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 17 8 (by decide)),⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 6 13 5 (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4538755) (.fork (leaf 132507191861423) (leaf 1109271653573446052925511303232))) (.fork (leaf 48185458718) (.fork (leaf 127008828055651) (leaf 990414902064898750246649135120)))) (.fork (.fork (leaf 55024167) (.fork (leaf 137997233119291) (leaf 1247920940039705221737177612408))) (.fork (leaf 140204578398331) (.fork (leaf 742796666782183246296282071052) (leaf 452771472107))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 13 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4424117) (.fork (leaf 467805692693) (leaf 141304358969537))) (.fork (leaf 26941189365777) (.fork (leaf 62129722466349) (leaf 460288582399)))) (.fork (.fork (leaf 681) (.fork (leaf 124805778268291) (leaf 475322802985))) (.fork (.fork (leaf 4522493) (leaf 1005262323854377006304043515926)) (.fork (leaf 55777923) (leaf 53746059))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel)),⟨(incC true 24 49 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(monoC true 6 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69827109511255) (.fork (leaf 138005152948451) (leaf 4555265))) (.fork (leaf 99513654485043) (.fork (leaf 136903761928345) (leaf 4440451)))) (.fork (.fork (leaf 4473289) (.fork (leaf 102814740209691) (leaf 56711925))) (.fork (leaf 46732801155093) (.fork (leaf 47245819920) (leaf 133606032564323))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel)),⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384695) (.fork (leaf 1158778375661147563935220793428) (leaf 70927023825007))) (.fork (leaf 66528037642343) (.fork (leaf 42414448713) (leaf 110512261177481)))) (.fork (.fork (leaf 53401953) (.fork (leaf 1228113899115955196763739390064) (leaf 141303956119745))) (.fork (.fork (leaf 136903762043081) (leaf 128107668906121)) (.fork (leaf 16512158879041675419) (leaf 56498907))))) :=
  ⟨⟨⟨(endC h 26 true (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 4 3 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140200551833775) (.fork (leaf 133) (leaf 1188499817268455153417690808416))) (.fork (leaf 54483429) (.fork (leaf 931005867666333557036501631032) (leaf 4522487)))) (.fork (.fork (leaf 478410187567) (.fork (leaf 131403384971311) (leaf 140204578693311))) (.fork (leaf 70926889590897) (.fork (leaf 85216110813211) (leaf 16084264681195659291))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel)),⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 10 3 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 31 62 11 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136904835899593) (.fork (leaf 55990941) (leaf 106115288703145))) (.fork (leaf 44025258081) (.fork (leaf 35738221977645) (leaf 442032743119)))) (.fork (.fork (leaf 57826173) (.fork (leaf 18143619719177) (leaf 39192829977))) (.fork (.fork (leaf 134702322065461) (leaf 91818415939715)) (.fork (leaf 4456897) (leaf 1193447346517305449837751713954))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 47 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 28 9 (by decide)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4424081) (.fork (leaf 451160662759) (leaf 139105066262651))) (.fork (leaf 4522489) (.fork (leaf 4456873) (leaf 58384765)))) (.fork (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 470624609051) (leaf 97318524526737))) (.fork (leaf 89619526868995) (.fork (leaf 1129071441200555326253214793800) (leaf 62129856700463))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),⟨(incC true 13 26 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel)),⟨(incC true 26 52 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16512158879041937563) (.fork (leaf 139104127590573) (leaf 102814874558491))) (.fork (leaf 463107498759) (.fork (leaf 4456929) (leaf 4505999)))) (.fork (.fork (leaf 132506252353743) (.fork (leaf 58384657) (leaf 138004481400955))) (.fork (.fork (leaf 51272843340) (leaf 4440549)) (.fork (leaf 55417431) (leaf 41743278143))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 21 42 7 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel)),⟨(endC h 7 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 5 (by decide)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 767577834835439091427274178582) (.fork (leaf 1178595087880760525202285363292) (leaf 57252663))) (.fork (leaf 120406925860891) (.fork (leaf 16512123694669062235) (leaf 56335047)))) (.fork (.fork (leaf 5014111) (.fork (leaf 54319569) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 125906229502117) (leaf 476665144109)) (.fork (leaf 141304358985967) (leaf 54628696190))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 9 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55810695) (.fork (leaf 4473271) (leaf 43354087511))) (.fork (leaf 440556167885) (.fork (leaf 66528440148023) (leaf 139104933028021)))) (.fork (.fork (leaf 123708011454621) (.fork (leaf 472235418401) (leaf 4440499))) (.fork (.fork (leaf 38521659407) (leaf 99513654517813)) (.fork (leaf 4505987) (leaf 4407707))))) :=
  ⟨⟨⟨(monoC true 17 7 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 6 13 4 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel)),⟨(incC true 27 55 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 133606166782051) (.fork (leaf 54893079) (leaf 132506252353681))) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 140204578791547) (leaf 124808731320451)))) (.fork (.fork (leaf 50467438656) (.fork (leaf 452637237995) (leaf 134702322327605))) (.fork (leaf 4972590) (.fork (leaf 432904823479) (leaf 911196409186092210184164016176))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel)),⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),⟨(incC true 14 28 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),⟨(incC true 1 2 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4538781) (.fork (leaf 467671458581) (leaf 131404458745903))) (.fork (leaf 460154348287) (.fork (leaf 138001528610971) (leaf 679)))) (.fork (.fork (leaf 34638307647519) (.fork (leaf 96216999387271) (leaf 54155709))) (.fork (.fork (leaf 4465183) (leaf 53689057392)) (.fork (leaf 455858856691) (leaf 43433863553039))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel)),⟨(incC true 24 49 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 19 38 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 42951385169) (leaf 66524816023605))) (.fork (leaf 4555249) (.fork (leaf 132504104607917) (leaf 123709622395033)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4424137) (leaf 102814740275227))) (.fork (leaf 56695539) (.fork (leaf 29139004497941) (leaf 127008962797667))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 22 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54712833) (.fork (leaf 137997233135739) (leaf 4555259))) (.fork (leaf 92919001391241) (.fork (leaf 53385567) (leaf 141303956250849)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 1188499817268455151218130681952) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 127004935774343) (leaf 478275953455)) (.fork (leaf 140204578824415) (leaf 70927023743041))))) :=
  ⟨⟨⟨(monoC true 11 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel)),⟨(monoC true 4 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 85214097530899) (.fork (leaf 132506789388489) (leaf 55974555))) (.fork (leaf 43891023967) (.fork (leaf 95118293082253) (leaf 441898509007)))) (.fork (.fork (leaf 1238016210762704572061983604852) (.fork (leaf 57809787) (leaf 39058595863))) (.fork (leaf 4506059) (.fork (leaf 140203773255855) (leaf 88521223397525))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨(carry (bothC h 46 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel)),⟨(monoC true 28 8 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 47830836387863) (.fork (leaf 1109252612881106658073752371264) (leaf 133605898084451))) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 451026428647) (leaf 4473337)))) (.fork (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 58384753) (leaf 139105067032699))) (.fork (.fork (leaf 124807791796355) (leaf 65427989127267)) (.fork (leaf 50064736314) (leaf 85222151577731))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel)),⟨(incC true 13 26 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel)),⟨(endC h 55 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55237185) (.fork (leaf 139103322218709) (leaf 52642485))) (.fork (leaf 35736342749209) (.fork (leaf 911196409186092210183895384112) (leaf 4440477)))) (.fork (.fork (leaf 57072417) (.fork (leaf 131403384938543) (leaf 4522495))) (.fork (.fork (leaf 85216110796819) (leaf 136904835670185)) (.fork (leaf 56154801) (leaf 45099130993))))) :=
  ⟨⟨⟨(monoC true 14 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 24 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 6 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 35738356146207) (.fork (leaf 62127843434573) (leaf 57990033))) (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 61027123585067) (leaf 4522453)))) (.fork (.fork (leaf 53286355050) (.fork (leaf 55630449) (leaf 5218508))) (.fork (.fork (leaf 66524279136309) (leaf 140202833862863)) (.fork (leaf 4489713) (leaf 97318390276241))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),⟨(monoC true 16 7 (by decide)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 67626072694811) (.fork (leaf 107212249784323) (leaf 1218209169838954549289179250796))) (.fork (leaf 46574649350) (.fork (leaf 4538849) (leaf 4440571)))) (.fork (.fork (leaf 454113813233) (.fork (leaf 625) (leaf 767577834835439091427274276902))) (.fork (leaf 53221707) (.fork (leaf 141304224686305) (leaf 62126769446957))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 2 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 15 31 6 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 3 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 461630923525) (.fork (leaf 673482905652448238364382052364) (leaf 4538831))) (.fork (leaf 1242968575382764907675556167798) (.fork (leaf 127005338443943) (leaf 58219437)))) (.fork (.fork (leaf 96211495673871) (.fork (leaf 649) (leaf 85221748859011))) (.fork (.fork (leaf 139104664461493) (leaf 577)) (.fork (leaf 4563499) (leaf 4407755))))) :=
  ⟨⟨⟨(incC true 20 41 7 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522395) (.fork (leaf 56875785) (leaf 1109271653573455062323789299776))) (.fork (leaf 133606435217507) (.fork (leaf 990414902064898750246649167888) (leaf 55040553)))) (.fork (.fork (leaf 137996964618331) (.fork (leaf 1049843277800703140339202981928) (leaf 138005018534011))) (.fork (leaf 125908377215173) (.fork (leaf 117110136348821) (leaf 4440501))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),⟨(monoC true 23 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53025075) (.fork (leaf 35736342732825) (leaf 141304358904033))) (.fork (leaf 62125695688749) (.fork (leaf 86322064891931) (leaf 128107668906183)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 46173003905) (leaf 443777786579))) (.fork (.fork (leaf 124806046703747) (leaf 58039191)) (.fork (leaf 135804250415303) (leaf 66524279119897))))) :=
  ⟨⟨⟨(monoC true 2 2 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel)),⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53762445) (.fork (leaf 69827109511223) (leaf 138005287166179))) (.fork (leaf 57629541) (.fork (leaf 99509896421429) (leaf 4465183)))) (.fork (.fork (leaf 4506057) (.fork (leaf 120406926254107) (leaf 464584073995))) (.fork (leaf 125909316690019) (.fork (leaf 54843921) (leaf 132506252353737))))) :=
  ⟨⟨⟨(monoC true 6 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 27 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),⟨(monoC true 12 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997098901595) (.fork (leaf 58384705) (leaf 141304224768237))) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 633) (leaf 66528305913909)))) (.fork (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 141303419248833) (leaf 99517815234611))) (.fork (.fork (leaf 89619258433539) (leaf 1129071441495734758279226654792)) (.fork (leaf 62129856897071) (leaf 132507057823917))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),⟨(endC h 31 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56515293) (.fork (leaf 1105924) (leaf 1188490447982663666200514658400))) (.fork (leaf 54499815) (.fork (leaf 123709085573321) (leaf 931005867666333557036501762104)))) (.fork (.fork (leaf 7129) (.fork (leaf 105015105872015) (leaf 1262776220732490710621275799678))) (.fork (.fork (leaf 16079760531812474907) (leaf 458677773053)) (.fork (leaf 657) (leaf 33538661785629))))) :=
  ⟨⟨⟨(monoC true 21 6 (by decide)),⟨(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 10 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(limitC h true),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4587999) (.fork (leaf 980510172086854270676569718796) (leaf 53975463))) (.fork (leaf 473711993635) (.fork (leaf 585) (leaf 138003542139035)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 56924943) (leaf 47832447000599))) (.fork (.fork (leaf 4489665) (leaf 4456849)) (.fork (leaf 140204577906811) (leaf 4473257))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩⟩,⟨(incC true 28 56 9 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel)),⟨(monoC true 23 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4588025) (leaf 4522433))) (.fork (leaf 4489617) (.fork (leaf 39729766433) (leaf 138003676356763)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 4407807) (leaf 1163737994057486516208356474966))) (.fork (leaf 70926889590849) (.fork (leaf 85214231748627) (leaf 16084282273381965851))))) (.fork (.fork (.fork (leaf 128108474212521) (.fork (leaf 56007327) (leaf 136902151184565))) (.fork (leaf 44562194537) (.fork (leaf 68723570810925) (leaf 442166977231)))) (.fork (.fork (leaf 56628540203047) (.fork (leaf 57842559) (leaf 130303738880045))) (.fork (.fork (leaf 123709890961621) (leaf 55597677)) (.fork (leaf 42548682827) (leaf 53418339)))))) (.fork (.fork (.fork (.fork (leaf 97318524526761) (.fork (leaf 107211444477955) (leaf 139104396091565))) (.fork (leaf 86322065858587) (.fork (leaf 9328181252) (leaf 792339658304644127970357018656)))) (.fork (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 4456847) (leaf 54516201))) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4588023) (leaf 138005018271867))))) (.fork (.fork (.fork (leaf 130303738617901) (.fork (leaf 1198399711211152762293703704676) (leaf 1000319630567095617528907464724))) (.fork (leaf 41206341687) (.fork (leaf 141304358904001) (leaf 4522455)))) (.fork (.fork (leaf 56318661) (.fork (leaf 103915996946589) (leaf 689))) (.fork (.fork (leaf 113811198713999) (leaf 124806583574659)) (.fork (leaf 475457037097) (leaf 54225993848))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135804115935383) (.fork (leaf 55794309) (leaf 4407735))) (.fork (leaf 43219853397) (.fork (leaf 1183547452574598831010953281630) (leaf 440421933773)))) (.fork (.fork (leaf 106113677893777) (.fork (leaf 1074605100974805312646807699506) (leaf 38118957065))) (.fork (leaf 99509627953189) (.fork (leaf 4473219) (leaf 34636831121435))))) (.fork (.fork (.fork (leaf 4538825) (.fork (leaf 120409073868827) (leaf 56728311))) (.fork (leaf 125909316427875) (.fork (leaf 54860307) (leaf 123709085524113)))) (.fork (.fork (leaf 137997098901563) (.fork (leaf 1247920940039696207939779362936) (leaf 139105066770555))) (.fork (.fork (leaf 124807926014083) (leaf 85222285795459)) (.fork (leaf 452503003883) (leaf 123709890928797)))))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (.fork (leaf 467537224469) (leaf 70926621089857))) (.fork (leaf 85218258280467) (.fork (leaf 460020114175) (leaf 673)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 54139323) (leaf 1143928535577249675705230409806))) (.fork (leaf 44535523155985) (.fork (leaf 140204444672183) (leaf 4506029))))) (.fork (.fork (.fork (leaf 4538837) (.fork (leaf 455724622579) (leaf 25840603766799))) (.fork (leaf 42817151055) (.fork (leaf 53598585) (leaf 4506097)))) (.fork (.fork (leaf 470893077275) (.fork (leaf 132503030833321) (leaf 67626072629275))) (.fork (.fork (leaf 99509627953203) (leaf 107213323526147)) (.fork (leaf 4424173) (leaf 141304358510783)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4563499) (.fork (leaf 54696447) (leaf 4489723))) (.fork (leaf 51809779796) (.fork (leaf 55450203) (leaf 42334217805837)))) (.fork (.fork (leaf 132507057856721) (.fork (leaf 57285435) (leaf 141304224686273))) (.fork (leaf 62125695672337) (.fork (leaf 56367819) (leaf 54352341))))) (.fork (.fork (.fork (leaf 4587983) (.fork (leaf 62127843418129) (leaf 1242968575382764907675556429942))) (.fork (leaf 476933612333) (.fork (leaf 140204578889951) (leaf 96214717030447)))) (.fork (.fork (leaf 70927023808577) (.fork (leaf 128108608430249) (leaf 106115288719541))) (.fork (.fork (leaf 43756789853) (leaf 4407775)) (.fork (leaf 94018647187587) (leaf 139104664330421)))))) (.fork (.fork (.fork (.fork (leaf 123708011454609) (.fork (leaf 4571523) (leaf 4538779))) (.fork (leaf 48453926946) (.fork (leaf 129207851573347) (leaf 450892194535)))) (.fork (.fork (leaf 137996964618299) (.fork (leaf 1049843277505555235159850156072) (leaf 4571561))) (.fork (leaf 841863304062557166928214507540) (.fork (leaf 139105067229307) (leaf 4571585))))) (.fork (.fork (.fork (leaf 49796268086) (.fork (leaf 4506083) (leaf 4538769))) (.fork (leaf 55220799) (.fork (leaf 134702591025205) (leaf 138003407790235)))) (.fork (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 70926889525313) (leaf 85216110829595))) (.fork (.fork (leaf 136905372803241) (leaf 136901614280873)) (.fork (leaf 44964896879) (leaf 4424109))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440533) (.fork (leaf 48930482233353) (leaf 55614063))) (.fork (leaf 53565813) (.fork (leaf 4424177) (leaf 57465681)))) (.fork (.fork (leaf 132503030849709) (.fork (leaf 67626206978075) (leaf 107211712913411))) (.fork (leaf 703197093815532109814848192524) (.fork (leaf 1129066605497276867736515969096) (leaf 120407060602907))))) (.fork (.fork (.fork (leaf 56548065) (.fork (leaf 792339658304644129070137147440) (leaf 4489697))) (.fork (leaf 54663675) (.fork (leaf 123709085573265) (leaf 58384665)))) (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 51407077454) (leaf 4473237))) (.fork (.fork (leaf 453979579121) (leaf 42334217707533)) (.fork (leaf 623) (leaf 92918464454791)))))) (.fork (.fork (.fork (.fork (leaf 53205321) (.fork (leaf 822053845287203943693542834188) (leaf 141304224751841))) (.fork (leaf 16516610251866202171) (.fork (leaf 461496689413) (leaf 106115691372719)))) (.fork (.fork (leaf 42686259806) (.fork (leaf 70927023349823) (leaf 1242966761957119472988094644342))) (.fork (.fork (leaf 100617059377319) (leaf 58203051)) (.fork (leaf 4522423) (leaf 647))))) (.fork (.fork (.fork (leaf 136905641205941) (.fork (leaf 57662313) (leaf 575))) (.fork (leaf 4530727) (.fork (leaf 1134023806189555049689116655690) (leaf 140203907735727)))) (.fork (.fork (leaf 4440475) (.fork (leaf 464852542219) (leaf 99515801968661))) (.fork (.fork (leaf 48051224604) (leaf 127008828317795)) (.fork (leaf 990414902064898750246514917392) (leaf 137997233119323))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1049843277800734667185862017064) (leaf 58384725))) (.fork (leaf 140204578660475) (.fork (leaf 50601672770) (leaf 1079557465668652625655670014100)))) (.fork (.fork (leaf 4972718) (.fork (leaf 139103322218653) (leaf 911196409186092210184164016208))) (.fork (leaf 4571549) (.fork (leaf 57105189) (leaf 131403384741935))))) (.fork (.fork (.fork (leaf 66526426865689) (.fork (leaf 141304358969569) (leaf 35737416622125))) (.fork (leaf 85218258542619) (.fork (leaf 68727060930605) (leaf 56187573)))) (.fork (.fork (leaf 138001260109979) (.fork (leaf 45636067449) (leaf 69823216672815))) (.fork (.fork (leaf 443643552467) (leaf 1143928535577249675705230868558)) (.fork (leaf 136905775308983) (leaf 124805644050563)))))) (.fork (.fork (.fork (.fork (leaf 58022805) (.fork (leaf 693292364427837485998026178580) (leaf 53823291506))) (.fork (leaf 1005271995260933923337441165334) (.fork (leaf 641) (leaf 128106594902153)))) (.fork (.fork (leaf 69827109511271) (.fork (leaf 4588017) (leaf 88521223381137))) (.fork (leaf 132503030833297) (.fork (leaf 4432411) (leaf 4456905))))) (.fork (.fork (.fork (leaf 4506093) (.fork (leaf 120406926319643) (leaf 464449839883))) (.fork (leaf 129207986053219) (.fork (leaf 137997098901619) (leaf 4588027)))) (.fork (.fork (leaf 52212482138) (.fork (leaf 95117218521101) (leaf 110511187435657))) (.fork (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072)) (.fork (leaf 4506031) (leaf 16516663028424859803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 931005867408065628105368862776) (leaf 4473335))) (.fork (leaf 58399683) (.fork (leaf 96218744217647) (leaf 140204578824383)))) (.fork (.fork (leaf 70926621089897) (.fork (leaf 132506789388457) (leaf 458543538941))) (.fork (leaf 136901614297269) (.fork (leaf 655) (leaf 53959077))))) (.fork (.fork (.fork (leaf 4424181) (.fork (leaf 583) (leaf 101716972740661))) (.fork (leaf 56908557) (.fork (leaf 4424129) (leaf 133605897822307)))) (.fork (.fork (leaf 55073325) (.fork (leaf 4497955) (leaf 58384761))) (.fork (.fork (leaf 4555177) (leaf 140204713140347)) (.fork (leaf 4555201) (leaf 4506001)))))) (.fork (.fork (.fork (.fork (leaf 101716973494325) (.fork (leaf 593) (leaf 138003407855771))) (.fork (leaf 121506572230797) (.fork (leaf 105015105871919) (leaf 4432411)))) (.fork (.fork (leaf 16079778123998781467) (.fork (leaf 136905372803273) (leaf 458812007165))) (.fork (leaf 101716973658265) (.fork (leaf 665) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 4440461) (.fork (leaf 141302345244833) (leaf 473846227747))) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 31338296188937) (leaf 52883652708)))) (.fork (.fork (leaf 455456154355) (.fork (leaf 635) (leaf 35737953558581))) (.fork (.fork (leaf 68727329169461) (leaf 1228113899115955198964373258352)) (.fork (leaf 57449295) (leaf 106114751783085)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709622493385) (.fork (leaf 1129071441495703231432567619656) (leaf 69826572574767))) (.fork (leaf 16516663028425121947) (.fork (leaf 86322065793051) (leaf 56531679)))) (.fork (.fork (leaf 80814775779332) (.fork (leaf 792339658304644129070137081888) (leaf 4424161))) (.fork (leaf 54532587) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068))))) (.fork (.fork (.fork (leaf 55401045) (.fork (leaf 4522421) (leaf 615))) (.fork (leaf 767577834835439090877182820374) (.fork (leaf 434515632827) (leaf 35736342732817)))) (.fork (.fork (leaf 132507192074449) (.fork (leaf 141304358772929) (leaf 68726792233005))) (.fork (.fork (leaf 16516627844052246619) (leaf 139100905971885)) (.fork (leaf 124801482793059) (leaf 5014110)))))) (.fork (.fork (.fork (.fork (leaf 54303183) (.fork (leaf 4407759) (leaf 99517413531813))) (.fork (leaf 58186665) (.fork (leaf 105015105904807) (leaf 141304358985975)))) (.fork (.fork (leaf 54494462076) (.fork (leaf 4407703) (leaf 645))) (.fork (leaf 53778831) (.fork (leaf 66528440279095) (leaf 138005018599603))))) (.fork (.fork (.fork (leaf 123705863938193) (.fork (leaf 57645927) (leaf 68725718556749))) (.fork (leaf 569) (.fork (leaf 99509627953173) (leaf 4497955)))) (.fork (.fork (leaf 4587977) (.fork (leaf 132507192058031) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 464718308107) (leaf 129208120270947)) (.fork (leaf 54876693) (leaf 132505178546321))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137997233119347) (.fork (leaf 58384717) (leaf 140204578857083))) (.fork (leaf 124808194449539) (.fork (leaf 98416693764227) (leaf 55253571)))) (.fork (.fork (leaf 134702322458677) (.fork (leaf 35736342749201) (leaf 911196408632676376074215096368))) (.fork (leaf 4522397) (.fork (leaf 57088803) (leaf 105015105675311))))) (.fork (.fork (.fork (leaf 123710025179351) (.fork (leaf 56171187) (leaf 45501833335))) (.fork (leaf 443509318355) (.fork (leaf 1143928535060736335292688089166) (leaf 58006419)))) (.fork (.fork (leaf 4555181) (.fork (leaf 4440573) (leaf 1084509830362490931464203714614))) (.fork (.fork (leaf 639) (leaf 35737953542169)) (.fork (leaf 4530727) (leaf 106114751766673)))))) (.fork (.fork (.fork (.fork (leaf 136904298930377) (.fork (leaf 955748349207967563039883952259) (leaf 46843117578))) (.fork (leaf 4588001) (.fork (leaf 58384685) (leaf 130304007577645)))) (.fork (.fork (leaf 4522491) (.fork (leaf 51944013910) (leaf 454248047345))) (.fork (.fork (leaf 4424157) (leaf 110512261111943)) (.fork (leaf 436126442177) (leaf 4456879))))) (.fork (.fork (.fork (leaf 141304224555201) (.fork (leaf 123709622509769) (leaf 138004616012003))) (.fork (leaf 461765157637) (.fork (leaf 140200686117039) (leaf 124802288115811)))) (.fork (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 985462536780692576485103419406) (leaf 931005867666333555936184696888))) (.fork (.fork (leaf 4407799) (leaf 58383297)) (.fork (leaf 85214231765019) (leaf 136905372803301)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55958169) (.fork (leaf 101717107974313) (leaf 653))) (.fork (leaf 67624193450011) (.fork (leaf 53942691) (leaf 134705544077493)))) (.fork (.fork (leaf 99513654485013) (.fork (leaf 4596271) (leaf 4571547))) (.fork (leaf 56892171) (.fork (leaf 30238650343447) (leaf 1109271653573455062324326301760))))) (.fork (.fork (.fork (leaf 129207851311203) (.fork (leaf 990414901474535384244131266576) (leaf 55056939))) (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 139105067163771) (leaf 95115071070253)))) (.fork (.fork (leaf 4596271) (.fork (leaf 4555235) (leaf 4571537))) (.fork (.fork (leaf 452368769771) (leaf 18144022437905)) (.fork (leaf 911196409186092209084383756336) (leaf 4424093)))))) (.fork (.fork (.fork (.fork (leaf 96218475782191) (.fork (leaf 85218258313243) (leaf 132506789159081))) (.fork (leaf 56138415) (.fork (leaf 671) (leaf 4505997)))) (.fork (.fork (leaf 54122937) (.fork (leaf 473980461859) (leaf 4440493))) (.fork (leaf 455590388467) (.fork (leaf 5218380) (leaf 53582199))))) (.fork (.fork (.fork (leaf 4456945) (.fork (leaf 470758843163) (leaf 106114751766697))) (.fork (leaf 1267728283084220674327277207680) (.fork (leaf 136903762026697) (leaf 89620063739907)))) (.fork (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 125909315919971) (leaf 46440415236))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4522465)) (.fork (leaf 54680061) (leaf 58384669))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407803) (.fork (leaf 55433817) (leaf 41877512257))) (.fork (leaf 110510650499207) (.fork (leaf 35736342700049) (leaf 57269049)))) (.fork (.fork (leaf 1064700371882249584611865968782) (.fork (leaf 141304224751809) (leaf 35737416605713))) (.fork (leaf 16512106102483017787) (.fork (leaf 56351433) (leaf 54335955))))) (.fork (.fork (.fork (leaf 4506063) (.fork (leaf 96218610196615) (leaf 476799378221))) (.fork (leaf 141304358985919) (.fork (leaf 70927023808625) (leaf 4522391)))) (.fork (.fork (leaf 55827081) (.fork (leaf 43488321625) (leaf 85221614641283))) (.fork (.fork (leaf 440690401997) (leaf 472369652513)) (.fork (leaf 68725718491165) (leaf 38655893521)))))) (.fork (.fork (.fork (.fork (leaf 4538755) (.fork (leaf 132507191861423) (leaf 1109271653573446052925511303232))) (.fork (leaf 48185458718) (.fork (leaf 127008828055651) (leaf 990414902064898750246649135120)))) (.fork (.fork (leaf 55024167) (.fork (leaf 137997233119291) (leaf 1247920940039705221737177612408))) (.fork (leaf 140204578398331) (.fork (leaf 742796666782183246296282071052) (leaf 452771472107))))) (.fork (.fork (.fork (leaf 4424117) (.fork (leaf 467805692693) (leaf 141304358969537))) (.fork (leaf 26941189365777) (.fork (leaf 62129722466349) (leaf 460288582399)))) (.fork (.fork (leaf 681) (.fork (leaf 124805778268291) (leaf 475322802985))) (.fork (.fork (leaf 4522493) (leaf 1005262323854377006304043515926)) (.fork (leaf 55777923) (leaf 53746059)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827109511255) (.fork (leaf 138005152948451) (leaf 4555265))) (.fork (leaf 99513654485043) (.fork (leaf 136903761928345) (leaf 4440451)))) (.fork (.fork (leaf 4473289) (.fork (leaf 102814740209691) (leaf 56711925))) (.fork (leaf 46732801155093) (.fork (leaf 47245819920) (leaf 133606032564323))))) (.fork (.fork (.fork (leaf 58384695) (.fork (leaf 1158778375661147563935220793428) (leaf 70927023825007))) (.fork (leaf 66528037642343) (.fork (leaf 42414448713) (leaf 110512261177481)))) (.fork (.fork (leaf 53401953) (.fork (leaf 1228113899115955196763739390064) (leaf 141303956119745))) (.fork (.fork (leaf 136903762043081) (leaf 128107668906121)) (.fork (leaf 16512158879041675419) (leaf 56498907)))))) (.fork (.fork (.fork (.fork (leaf 140200551833775) (.fork (leaf 133) (leaf 1188499817268455153417690808416))) (.fork (leaf 54483429) (.fork (leaf 931005867666333557036501631032) (leaf 4522487)))) (.fork (.fork (leaf 478410187567) (.fork (leaf 131403384971311) (leaf 140204578693311))) (.fork (leaf 70926889590897) (.fork (leaf 85216110813211) (leaf 16084264681195659291))))) (.fork (.fork (.fork (leaf 136904835899593) (.fork (leaf 55990941) (leaf 106115288703145))) (.fork (leaf 44025258081) (.fork (leaf 35738221977645) (leaf 442032743119)))) (.fork (.fork (leaf 57826173) (.fork (leaf 18143619719177) (leaf 39192829977))) (.fork (.fork (leaf 134702322065461) (leaf 91818415939715)) (.fork (leaf 4456897) (leaf 1193447346517305449837751713954))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424081) (.fork (leaf 451160662759) (leaf 139105066262651))) (.fork (leaf 4522489) (.fork (leaf 4456873) (leaf 58384765)))) (.fork (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 470624609051) (leaf 97318524526737))) (.fork (leaf 89619526868995) (.fork (leaf 1129071441200555326253214793800) (leaf 62129856700463))))) (.fork (.fork (.fork (leaf 16512158879041937563) (.fork (leaf 139104127590573) (leaf 102814874558491))) (.fork (leaf 463107498759) (.fork (leaf 4456929) (leaf 4505999)))) (.fork (.fork (leaf 132506252353743) (.fork (leaf 58384657) (leaf 138004481400955))) (.fork (.fork (leaf 51272843340) (leaf 4440549)) (.fork (leaf 55417431) (leaf 41743278143)))))) (.fork (.fork (.fork (.fork (leaf 767577834835439091427274178582) (.fork (leaf 1178595087880760525202285363292) (leaf 57252663))) (.fork (leaf 120406925860891) (.fork (leaf 16512123694669062235) (leaf 56335047)))) (.fork (.fork (leaf 5014111) (.fork (leaf 54319569) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 125906229502117) (leaf 476665144109)) (.fork (leaf 141304358985967) (leaf 54628696190))))) (.fork (.fork (.fork (leaf 55810695) (.fork (leaf 4473271) (leaf 43354087511))) (.fork (leaf 440556167885) (.fork (leaf 66528440148023) (leaf 139104933028021)))) (.fork (.fork (leaf 123708011454621) (.fork (leaf 472235418401) (leaf 4440499))) (.fork (.fork (leaf 38521659407) (leaf 99513654517813)) (.fork (leaf 4505987) (leaf 4407707))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133606166782051) (.fork (leaf 54893079) (leaf 132506252353681))) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 140204578791547) (leaf 124808731320451)))) (.fork (.fork (leaf 50467438656) (.fork (leaf 452637237995) (leaf 134702322327605))) (.fork (leaf 4972590) (.fork (leaf 432904823479) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (leaf 4538781) (.fork (leaf 467671458581) (leaf 131404458745903))) (.fork (leaf 460154348287) (.fork (leaf 138001528610971) (leaf 679)))) (.fork (.fork (leaf 34638307647519) (.fork (leaf 96216999387271) (leaf 54155709))) (.fork (.fork (leaf 4465183) (leaf 53689057392)) (.fork (leaf 455858856691) (leaf 43433863553039)))))) (.fork (.fork (.fork (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 42951385169) (leaf 66524816023605))) (.fork (leaf 4555249) (.fork (leaf 132504104607917) (leaf 123709622395033)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4424137) (leaf 102814740275227))) (.fork (leaf 56695539) (.fork (leaf 29139004497941) (leaf 127008962797667))))) (.fork (.fork (.fork (leaf 54712833) (.fork (leaf 137997233135739) (leaf 4555259))) (.fork (leaf 92919001391241) (.fork (leaf 53385567) (leaf 141303956250849)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 1188499817268455151218130681952) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 127004935774343) (leaf 478275953455)) (.fork (leaf 140204578824415) (leaf 70927023743041))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85214097530899) (.fork (leaf 132506789388489) (leaf 55974555))) (.fork (leaf 43891023967) (.fork (leaf 95118293082253) (leaf 441898509007)))) (.fork (.fork (leaf 1238016210762704572061983604852) (.fork (leaf 57809787) (leaf 39058595863))) (.fork (leaf 4506059) (.fork (leaf 140203773255855) (leaf 88521223397525))))) (.fork (.fork (.fork (leaf 47830836387863) (.fork (leaf 1109252612881106658073752371264) (leaf 133605898084451))) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 451026428647) (leaf 4473337)))) (.fork (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 58384753) (leaf 139105067032699))) (.fork (.fork (leaf 124807791796355) (leaf 65427989127267)) (.fork (leaf 50064736314) (leaf 85222151577731)))))) (.fork (.fork (.fork (.fork (leaf 55237185) (.fork (leaf 139103322218709) (leaf 52642485))) (.fork (leaf 35736342749209) (.fork (leaf 911196409186092210183895384112) (leaf 4440477)))) (.fork (.fork (leaf 57072417) (.fork (leaf 131403384938543) (leaf 4522495))) (.fork (.fork (leaf 85216110796819) (leaf 136904835670185)) (.fork (leaf 56154801) (leaf 45099130993))))) (.fork (.fork (.fork (leaf 35738356146207) (.fork (leaf 62127843434573) (leaf 57990033))) (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 61027123585067) (leaf 4522453)))) (.fork (.fork (leaf 53286355050) (.fork (leaf 55630449) (leaf 5218508))) (.fork (.fork (leaf 66524279136309) (leaf 140202833862863)) (.fork (leaf 4489713) (leaf 97318390276241)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67626072694811) (.fork (leaf 107212249784323) (leaf 1218209169838954549289179250796))) (.fork (leaf 46574649350) (.fork (leaf 4538849) (leaf 4440571)))) (.fork (.fork (leaf 454113813233) (.fork (leaf 625) (leaf 767577834835439091427274276902))) (.fork (leaf 53221707) (.fork (leaf 141304224686305) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 461630923525) (.fork (leaf 673482905652448238364382052364) (leaf 4538831))) (.fork (leaf 1242968575382764907675556167798) (.fork (leaf 127005338443943) (leaf 58219437)))) (.fork (.fork (leaf 96211495673871) (.fork (leaf 649) (leaf 85221748859011))) (.fork (.fork (leaf 139104664461493) (leaf 577)) (.fork (leaf 4563499) (leaf 4407755)))))) (.fork (.fork (.fork (.fork (leaf 4522395) (.fork (leaf 56875785) (leaf 1109271653573455062323789299776))) (.fork (leaf 133606435217507) (.fork (leaf 990414902064898750246649167888) (leaf 55040553)))) (.fork (.fork (leaf 137996964618331) (.fork (leaf 1049843277800703140339202981928) (leaf 138005018534011))) (.fork (leaf 125908377215173) (.fork (leaf 117110136348821) (leaf 4440501))))) (.fork (.fork (.fork (leaf 53025075) (.fork (leaf 35736342732825) (leaf 141304358904033))) (.fork (leaf 62125695688749) (.fork (leaf 86322064891931) (leaf 128107668906183)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 46173003905) (leaf 443777786579))) (.fork (.fork (leaf 124806046703747) (leaf 58039191)) (.fork (leaf 135804250415303) (leaf 66524279119897))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53762445) (.fork (leaf 69827109511223) (leaf 138005287166179))) (.fork (leaf 57629541) (.fork (leaf 99509896421429) (leaf 4465183)))) (.fork (.fork (leaf 4506057) (.fork (leaf 120406926254107) (leaf 464584073995))) (.fork (leaf 125909316690019) (.fork (leaf 54843921) (leaf 132506252353737))))) (.fork (.fork (.fork (leaf 137997098901595) (.fork (leaf 58384705) (leaf 141304224768237))) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 633) (leaf 66528305913909)))) (.fork (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 141303419248833) (leaf 99517815234611))) (.fork (.fork (leaf 89619258433539) (leaf 1129071441495734758279226654792)) (.fork (leaf 62129856897071) (leaf 132507057823917)))))) (.fork (.fork (.fork (.fork (leaf 56515293) (.fork (leaf 1105924) (leaf 1188490447982663666200514658400))) (.fork (leaf 54499815) (.fork (leaf 123709085573321) (leaf 931005867666333557036501762104)))) (.fork (.fork (leaf 7129) (.fork (leaf 105015105872015) (leaf 1262776220732490710621275799678))) (.fork (.fork (leaf 16079760531812474907) (leaf 458677773053)) (.fork (leaf 657) (leaf 33538661785629))))) (.fork (.fork (.fork (leaf 4587999) (.fork (leaf 980510172086854270676569718796) (leaf 53975463))) (.fork (leaf 473711993635) (.fork (leaf 585) (leaf 138003542139035)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 56924943) (leaf 47832447000599))) (.fork (.fork (leaf 4489665) (leaf 4456849)) (.fork (leaf 140204577906811) (leaf 4473257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [185757470720,984185451792022408108281874,14183886583664689,3961659608259595000986059673666,127596536630518583369,8451416384296620163979120717,8451416384296690532723298383,4586521565243456971681755232042199650414,122368679916897112187,8151540208433283004430651516,249909548939914121155780638291834605697,3822993396831870252159535779970,4001278522268382470115626193028,36775956613,38386765958,38923702407,40534511752,41071448201,43219193994,49125494923,51273240716,51810177165,53957922958,54494859407,55568732304,56105668753,57179541650,57716478099,58253414548,59327287445,59864223894,60401160343,62548906136,64159715481,64696651930,66307461275,66844397724,68992143517,170744811678,118212059720505757855,118608380885760872608,1901354979490,1907260625059,127989809984170758309,15624128417435824,15575371702440113,1038482444534174224814260,8451416384314775299976958148,1761687081158,293746477541051749406670909783456389397697630414,120541450448,122688147666,1439801270833192475938840372119165069064391943890276570,146312696027,150605435101,148996395230,145238757599,133428187361,147384996066,162678575331,54766538980,281811264703101614960239757234191732965,7962944238798538692620816617,955396255074551249113322,329669071140211767414142190870798504173,129132171503,133426352368,114098213105,118260847290719539444,281815159004974887521045105129060307209,1344012992422486294958008871585589908982561201649193237,244597424051107799771622916636940865815,252573684006177816238196290913606439192,4480886232084468765333199606135119810841,8153984033592630577723019548,4482700129461215894136961126892461297950,281815158975264327168581929053797486884,148461097253,150606221607,1840079802664,3644632100508856551023087980847,43812342201985809133755960339599667,15324652449206583,1797660381498,1803565961531,15320253865824572,1031704150026294503215423,1798198038852,311057201673539447808240220712296157515,148997968204,126769088193474859342,1846523040079,1852427899217,121503641340619854162,1834710438227,15223485031092577,25151980588367353846827924534792546,14682447462109541,337644682622688423273093138116352282982,121467801659600867687,15421421283807593,148459786607,15131114779873651,119089606531404501366,126764729727234609527,38682501290526603175637321275183071092642173,4721985020816235739213540194724495856001,32129357318943664109058115315831170,88066000847858773580431274631656733483131696583043,70581075010332554258768285503879,1051739546661867618931083,122688934292,5070913132336882697309108834712,127197027064102097305,129132630429,148458738078,122296565148254540194,127161046494980149678,1051739115552189626388911,8615850366254026133736362416,68800709502841121739191320940977,68364942519754471736135082152370,126372767029025149363,545036269375954353880857889208406452,546821161035156958010334044093551029,4692738435204877347167925724912043528635,1051738754028333201691077,8451413137669663191098036683,38944454999495923014058473184825807,1041729071504341245628882,121503834854666342868,126764681347112178133,123918058929422537175,4971874301383395579727426818520,124314230557874655705,8451413137669733559842214362,121936281575574475227,150607008220,563610084124321720607035296874336734,4736606528769869814110629977566932472294,303082807363423605350829432214898610664,69235813985132034476676201386474,20402606574,8533844405090736984523903471,1870148243952,15122317612913137,69235813985132070505473220350451,69907439983678096490954147074549,70581075010332608579074835452409,244587119903656015021492240195308130811,8451637449933398554631803388,15623750214062590,15474745450533375]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 53688118517196847779750531668804896558664188279901701236507757275879455981110162869740811509107858615170814873733531193788493689969098148636069897766938204456982834619579752131911536926652399642068286060783417318415105444604509595414124153634752441951339164712539075394161647640721769629317704604309499307204030762515106349771099541207272274732092059985076226847445912014235859774456772705223383902095725377733888890804304972394935173455623550214865896434333627711118990024043624655376875965475305132930692078042137089147992082133417512200889921969244543640295405846464355031041957605314018754093167736395628625034847406562351600347341832253998973266627560200229140235845141205213739702043381799549574187986341802373885165474163184254736411775884225957111665212763321633875833287444008496904049655726303339725775292947791434300658619633694737254499312750117535657159391944058456404545806003707975601437604319199800038746242920566648894965824283696341198094612124858423993807855101174779724587026670619233076853145416253560465817158427969049787984627787800714320602539724628159315375226825192994125139548607811357090044003928898167996256858293650753184477276387662536124733520485711038843178002227210921879687426127540464146435330124271668231920995013943280562901082441236185527142282866328950632673618635489631109524204173759066906240796004634222804182984778978245845772683422896664928739229361694662983244422904312593811884632585165565443783400934173467886012239261876427786617570458917528119311457876026767697845938776968947747852338559176180953882344290510216090735125189151616543090099860609836879206146278142995833932638343280615746914441351932915425331228851184732110302501231751360541012265974218388748017189100501384417769144258331136615535534385628653009401615487346721594287455270937644011979675842942458847308089706991687068820508452620927468473085196041704189517721361893775212499571939849509124436747914643948860957455181689903047352609371597531291688511742185490763501192552248019924854354625108614076770137794294648683426817672053519208596646374068305272398829624261767947714722403251643854167375951674793788389243926889045818272658291221090118404879377619528022377162454852898918813284248547254767199784256760489631467843372415455738835652047946881044176419646036620039638557738840063171523239628060121717032873838080438704680387449316306229639262880703293262401674564062994627994365600176874568582968571418829546961275696956750165216822107560887000044188112796734011607973237442874694482681093032424055696318433531550870023632239791772912567947115795808299698466577075624522269248649610247969631461274461266979287104657389766596106264541608614565355710598746689824001969370688695130533640132607216220127543381946325640811272264934440681628596491625670937565106457363695315028384229326218662810758282806845892815611525610376057002601272847760334146616313580043564966890491149413751294548877270606589435689630166567186614799925887920268865042858994229575644946622728831839411508173429205949418155765112100803438268569987642993979235576173246504232895587871234840185811915618695647050263101211787506288406511059847550009278108969239828192057171315434699009360507131513031100844218479326591125261375449675016638608069154012757867207220321202435099211251958195615965310277430466249574963731703801816064869596445429686366823274469733386225773192832239700657903831243579429171602802635030312736238846075377644099357564822502812260960384912289157934560558403182488155983302)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [145237971462,14981562944295431,1031694024650072796762636,129131385357,4736615763168766612058005986942802563600,7988688514827532859311526419,133427139092,69235815202176403069772645077528,69235818830280045900932190638619,147387617831,36348306535165232635871158169145899,281815078043705989663732045959830704698,15623756119839291,121900248380509000252,54762345021,76006292801014731719675900597689718104484476097090,76006292801014731719675900597247140372899712733768,46710264393,148457951827,1038482426519775446143597,36347989618887512621907166960292463,36997412994932236559293698757726838,1798197318263,122296560900822831747,576495316749756603471949587488772757,1845984662187,1038482372476579113145004,1845986103981,1857798705838,8451637449356940001351635634,4480888184989353745416208901944534766260,301819652241779611036573087169730688308700353219,4391787067029118440081069855437744116420,30506011840789485154589468643824327,968383087201198362727115,69235813991034974528477326054094,14836409692426959,67237149145333539506497916461064902861678645088978,1047162827177465469581827173991366969438206162213299855859441577901701389230277526064292795121,1882544196037971642628065409734719616191515402928147613930179407514819421603468101,64551381168364061853456919532360,4991683760158820886944415486793,25151445798269497118827035401327435,2463369707872201144949461135736944555560247511585612,128386078372599272272,549169008486515828000829894096393049,547384156441394481003522535983223642,2487482834616666842212128499647459912338085383344993,2495521093621986808262248766227399468946193012331362,2503559352627306774312369032807339025554300641317731,2519635870637946706412609565967218138770515899290469,4480845342746707803565624928476527203177,15276268031677290,300614905613042174073052745838492982286494045036,68146426756463839886567170741109,67928549309549612958184924877686,67710671862635386029802679014263,14735224557114234,4575714142308998702820921643899,124314375698778887038,15603919850086263618698322605072039568450461308598980709595844448614418325064030196608,3169205088571114717585278276482,147385455491,4586521565243390470136045589608084083594,2308597880853466532602515460541891543831436,20317618562148565466964223804550164036153524618826716056,2177967339659789561440058879420840522781596,4338039321449963725856814863261,4337971620718603565688125330334,35988392738107821196961038655267203012727715,148459983783,123918058931033346985,4912455596463784758257938600874,303472702211391326654403503,303467979844908465599124404,8451637449356935600889205685,29857420400348812579478538015904694,30506536735829361033118351235912631,2069083619378608670623304015164262036444088,32778473654423031971094801163097017,37970849813664483375029323816407994,36348603640773775629367404450026427,36997363477330665144080504037938108,36997413008230420575052420924675005,38433018487753313394195782588405443281425342,1546346097922869384084580750084390460462015,25962752096817538778953089885311936,36348613544294089912409603643020225,25962742118342495460176383590798274,338973910638288843731364207213693211587,4516285764802221305012859179972,321692972949234104031969997296585806789,2693854246634682870958395888582,3644650234838908665829292250055,3644650234838872628229737812936,3644650234838908665822849799113,332327446071478709594743429250420478922,3723869935610413541557664486347,2773092081736095763897082581964,4991683760158784831759117456333,4991683760158820886948710454222,288462110706147077643479683010251002831,3723878398533908756920509666256,4516285765982939033117445460945,4516285765982812925730270483410,4753961791930654664802058638291,4753999269073784576075503768532,4753999269073820604872522732501,4753999269073820613670763238358,4991675297235325671585865274327,273838817444890227954842297307277169624,3723878398533872701730916668377,4654951976229946064833425904602,327010534009101211001715308070612407259,3961620920271913868842934473692,3961659608259595000986596545501,3961659608259595000986596676574,4575714140242945341170752361439,4575714142308998702820923479008,4753999269073820613668615754721,4753999269073820613670764811234,4912455596463820795857493038051,4912455596463820787054957564900,4912455596463820795857494086629,4912455596463820795851050587110,4753961791930654664802059719655,30506011840787713942804651959948264,24443010694355593273983278281930270071191999465,10125714474249002219938788087332641783094023146,1367954215628293306848521123869823952851515063000110067,69235813991034974528477325005814,117023070021413377016,958948245615970334413817,1762224018426,1774036620283,1810011362300,1810548298749,1834173502462,1894310384639]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 89218384883004412932202178221652528746764435346245031250815611592388811034540518879733432803236381424970746147576717758857581616276160335089788455007596984910990953000643694954039081142505954236096719982470495878616062173930315651458434852339110514926162219979124412793037360986214942026994513582682339267644810110549522961036296238262585081566644639155372309331165927609844089173533051612033962810013707030380319297565395865946725784278274364134294466447598498781781041300442037467645783763185055022695858327465504089475292926468451594621108859629326051275734355766738233487449366264972419123068083565525362466343167225293879266978770083752550626850602585038579126741579386630728041914191134367761560236180567540780052671871374176965147343600345315302019724133865722781744451348365629008123757020044030753475406633167476620465107050686236263087905106172801296660704335659197268637726306365650190408181703085194189273556448224365029470577241597722775715086169862990647080011712815736214019948110914400401994322884471104842695173409602068797630092710807520593532160348809881647663206809772073921366200998752471040950592871841490050002782327406574974017499237572548674090930380508519356513746525198780903419794368726206370664727116790212818588738140686661403403854199075753460119277878160942939112668898450407032879529314973889353135300118161773439301867369565096192214326035767613196447121156112680814563934547856620814937568184871059242731927671308485024423052707423234832844919252623287184389283026046856834151180814862490192542296332676407685831612914370314739175074834644878880972804098324184414312521277552992464451031394371535335326711087186894340028697804055051229140093019652087506735319280393506527345550172061185801432870350044762187227939251436012143370413059664962514419195290559654891293600539752599932761728680041165153437320292697223747992917875558695803041061477837419978098556744398103639893281531590645205429244778259377465514809352932536952788282811836325342540050163832087422102378814953310995146208756594855060087689089612841422899814627456204551524509023859400135556406028750081011168594935212183027846076521291136311976639399200883432098573847036164556009616271989126805690419757199474482711490238639655042778166956275151912556131240271074607178048685041743050809468685292010963278650216331087442320798299719070470334402922781458233143978607448165522602049520171782002171870374170483817191985872375746380608973298943874060616683342829937325024550889852283287407263931899769605232128105752987265742106291614906583934325180242544805473391784822828354400436001148598797297653766250614005230295164313913367603233335353853742151119221572239518851076037935994088260814649986469111293620080235191034761663893467036783885505049838404695604435213063210071190583878165863737085310828239853942280430440455855928606731169398954213457736366837868201220894613174587723130015866904020301274003172913467590794836379824156897769939695600420854657457087680463468726662120647066547582677796180451133442195685324222918477799594203703604797436166111204306463620658704941099307833850230264096295276747945580823929742491602499983828114810223486776912020863258845598619656423448025892511672956959469428096635831891237452280863071221450091769476584282426339090980113201905698610804653709216553084958781504671857384173618002333699555999113069289879084344162845201370058579921080039107712220444278584573045275287341891414309600750079049)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [5486784809631421341623958737920,44785719597174923942692205560665089,44947978874004137306083783570953218,44785977091124784314196519618745347,43812421430149504133847051557016580,44786076203709068153779755927016453,45435113311025921607346067968168966,44461557650050641426996599906440199,366887698549772077062344155479580447752,578212002633638396551788109022761994,38803245693227757678421519636638503999542283,5397653126802873961831221793805,44217812128272677170821682524656655,44217990394058842542234905365320721,44218069622222537542325996582736915,44218168734806821381909232891008021,145236923414,145238627351,145239282712,145240069145,359576944572955039761373216648038552603,45515886342906384077954306606961695,147387552800,5437267208060006130627993768994,148457886755,148458935332,148459852837,5476881289317138299424765744167,44867027501375695995801217406473257,44867086978116139380684467528078379,148998493228,45029286778204909359192795416761390,45029346254945352744076045538366512,45029465118952888198867122942448690,36723439874639479528639016658143501472502835,126332283006326477876,69235813992955435547764557419575,167520763224560335256324199232987388566936011337474708182073,123125328637445149755,124314472455802131516,8615846824533484254498001982,118693294010553799743,119053577582696928321,123125280256248845379,1363491687994655660569698359465573878940638447817857241853301830,301819652241782937975669865843511874209756288074,168599646071640627519988157730390065953971755997251940488268,4542657041382540230140463385673344685134,4542657041382547483695381073448393118800,124710789224084608085,125539504332078912599,125539552713275216985,37572784662555618309919667941095155195253852,127989761602974454877,118296880485785015391,119053577583770801249,119089610778836276323,120710959421247788132,7991968198422224904444122215,300704261058283446787747518862065660389543253099,2447661063330048514261707173615736147557169653027951,2967424424514961720574726897470906058249330,362231181011123784804736582377740342389,961889436930902973355129,364890286119029095918406233184148296828,367548092994263448296351810618861720703,304413576891686010984105447355374998658,38620203875944978200125131056845956,281815159004980933183323050765439997061,281815159004980933183323050757386933382,2308629782568803804637782431802339120911495,281811264752620426047860531181550572680,32291636405231357677767748917236874,36348613544294975356125141701497996,36348613544294975410179333151954062,40729594281769365617581106336044176,25962752021863695240988312292725908,25962752021863695186934120842269846,25962752021862809743218582783792280,38782482959815115313539482408293530,40729594281769365617581106337092764,40729594281769217737377141439009949,40729564567581497429406656335910047,32940435828060668482454060588438689,32940752740710725539804434764240035,281815078043705991434781679190300431525,3723878398533656487157964772518,3005520094411442905564027346306787143685288,3016409130152912936394855333744603726451882,2940185879962622720579059421679887647085740,2940207153290293597214317723245588744934574,3005544026357473576047363135114132470994096,2967408469316297797656129390274429104002227,362234994638955640049776236956856423606,2967432401262328468139465179081774431311033,3054520755248058044302753289776961766134972,3010985885609848797614699641591396532917439,40242806535668758144696185444013249,212681753306747125441132805437084669124,1132580026283603082657536178681931587916998,64571126554218657544724111561931,88065688626536958410237262300772928968253761656013,9278111914186125189591546844328878103845934286,175756991068504940342545984981607121294364928513232,128285350109823019194969492106851390682,281811994919366157507995793282596869339,20051239430799757416204888411774199292816597413523461343,161562561265186265542407556048097719826171958637806303155429,87876359228822973338559290498475809830611243099519302762943025296545009,69909253375505328485190044751092,8533844406189608695457748214,1363652269184005917709800279798043139673319140159662786395346174,1051738321682768973370630,8424816769656296485252338952,2554350861391875654152300898329884454942299536790799,64551342482737834185323328935184,8151553195445514046972728594,69909257002875334939249959605524,8615847119681389467405227285,291121621600943313329662244648699139352,559878120757249813249029002637710619,29856974733472189069246165476152605,20449317397691727790729394252195893731620760012139369758,20712692780744147975120977248483694559225992342017250593,536331906920242107869504266342077730,547040583466300097239977017287218472,117417871476646876457,7965365632212632336587396397,281816538179116166556351096657953428783,4391782442639730035315768994933244040498,1051739150345117590459700,65252272841234244872065558091063,65252272845513925525963193029944,8534839054684247048303482172,65252272841234244674155075638590,1051739150345100408493376,7991961705168306560635376961,8151539913357442009743168836,3724005336778040008708384888133,4691407260097770480734517097130224358734,70580908382810644895949970019665,4722649634814009722271933780220228703571,4586521565253371361702783968074458273112,38944752140164938215969236926338394,38944752140167004341403877785998684,164259753417111880487732689999586712580369539024736871880030,212686864563100137711684613937781183839,4586521565401924166417029601062353180000,2308629786381926526730311248731898985583969,44866611522087620568610942036579683,297767842768886324823196557418796848484,281816538684202956582497904739791148389,5556109451831132139531326854504,2308629782568823617723482925987616550819177,8424816769656296485252339050,69451851452853045027949425825132,1038482426519775445095791,1390007563369841735866540662214295401723370691500011600625112435,22068053987224314990913578076607866,93319692922339490690746725823019568450163023168758035271220286749513083,3442486681920091236817020400595092789887437312712797492041976496621519307048786469622748544,44866938403547513268572046395282821,4333299087964581890869832687090734830982,123739399567896372868283351418914963974449155111379556167553168949692457357679967619030607192835156924384253329,124710547331526497684,35872846945367272044803873864425630758999445,37731153500126741857228047746315734024900992771234913588770037203654264257090479203165001508772496568930818692532,26746441527946944971717644419695656113379606429086553799304371644100186870626921644211835082173,980004454793563875274029101030262288610766874210882475723975328972530071490974641547621315361377025378734842156484,2448391814148713963530308778837713883280686157764037,303747420935432045086235867252012619206,303084186567286325070975250232911173066,1041729107541934894618059,7965372125466544049503442380,1048517509358860717888973,69909257002875335211928843457999,4393631044447306821712476560126812984785,93319692904503988659438388788593048991166006771180553989048738125026778,2415140153840282015210809400599950812530511355942365,576495772315336434556851234006439390,8507248038050211569595913697,65252272841234244872074148287971,38803245693227757678421519348375142498997732,38803181887362817565923407633934903673656806,8507248038050141200851736040,38803245693227757678420338756772017273738729,38803245693227757678420338630653635521320426,38803181890040095633605428129895940843410923,212686865177129277234371782578858366444,432660397084539586034087986762155694796488456410577160065815894116763518585047439480317,29856974723800044138110248872809982,84776729981597835977563264739755588537322761885183]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 3286231969974718698957048960131172255128176275019123951970175957299987873160077988311735360112370635008103497088350811735469943798342692557576883380137976026322322264187920588006882982308096355052503614166460921907485869894709309423770895410391982584965520343470355757329846233021168174274012094217644485270886334628648478646225300666547936583573371845153368020593558845640952739445532764202273198824345280849345764654324028953742757796794803187680454463132843103565644183279757864187589026123253659783736012620190407577675219645640269953424211913592704282096902250891254063611175552415268370547755584332950175733071048332156446435620883784910921149225413147238421563309990562765841074654038083661263578391091004344193260574687487600113974677171569876021636678247436258353872714457319212969967345372034153586992119950955791619998192847669260094171156317164453009918605273418853409920505995997157660234814733307540866392449223934539536546788464954259518367966537239713677203177665490592085974410687348084705457098420391460523250764521714923227523815180468408562020191080285419850366323774211062487723049817943666899211386969335938311360901303098321902330148822720279688703879549489073480452557673154622523545725139508439960503036520163154736078380810659290195875385480631039117791004760227371908642356666786383793181969799100466451498319028287457102421633015472460894215713645929075651935854814711015650897051849466259209452859694874287886931099876209465394545758683772141777606016795187195664779153056088020407414042169361025030619498126361156013982058656591366952955724805990014775694422572799592100168241701464081574967326855155337653387344202286426056290907317059487213425752133477232867405463386676003472777774574308632146195916214931594218979656394327467944729381611962801330455871397566278094820177264436600021950595789001015418774544274775824200560249189648469339957018612782434276881876033071346173772288972971851886463904348584420178871821725810246187214248382154938256130187714394546008589004838422496080834964994270773498036926070241158158055262348380369971502611054619912256898411281789805578471202178988226815845899389097645066272043387524070176957460041322332937287893043867528999282579921415990808325216703112546132428349768471898814861588792158459169820922954628038221438638545425272570525128328225931788687036549935145650117703662617238683412806672175301039932592258290139937167695396424694319621676839845790016156474275504785735290940941494887007874910998755511845862485930739803668305950087913685717699134966313690680563516948692723631138750613069752471856970216226780703868459993090401573288816077031962042570396992494929807495351100903893242280599027936623586799702786147160251427073689606771932715724019286503576040882366696384597296816150530535796994940960517177463802017158615969848860177958390951491660738695989248390881687652868053229518131667609992078643204828367539593399656949285683899310821602888782873392496755189517911903078382201822352345746985385805553480802625223323387096177101947362250116833078792746063188479346844845842873113281155495920662034980582889232829860253731474325711756140670102734036842338161037569213481528898281816581486696231853680926886587127637941066002115940981404931636335204755540629359267467671642649451023719058822580122924817417100226299132359440537531433867973850558192126749975999516072789382131423193974692804558400693442019938021433744334220616582249927228587372498625422761824159228791326098102883201797241063734431819100151952140858499490197996202700911115051876874)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [694494991807790821156140226281227604784756183474116097,4646863663891627600460940204167673255429,124710692467061364230,2415140153840281348648739536257307215911601737668127,69909257002873137187027163321888,8533844848983537250784548385,1323520501884420503410255345146315741292147040444511627212068386,1845983221286,8369173125208409307160057384,21268923138627950267276329494016416511377334763762226734,694494991450978897979650256016656112422382399378429593,93546453385868145615297075396640019069253811705500,764470114718924010783512221177981350940527163069243206545889402487274837673,4646878104967265400450282054610588898987,420225425039071097194449215748726835431400913447407646200204064076875967683576188737205,8369173124109462812522026679,4585639426092480403277681792725,25962752021862366913267822138005207,307071221517524085315119916800511416026,764385595231816624923789960845096263704868154023830504085221976623141721823,4677450348870318467740678905837886707426,10750195224851652970192670477069933422734218987,20721069747036185172960396389223105014427036432510588655,30506011845625926320801134388352752,764474927069399878960349389390701086275497817366304875838046248926206596850,4692071856823952525224060317288225380092,4605853704487773869054984192338817189304963805789404662757742710719501044775108810406591674120018601307117309,36348613544293647100473243922863874,15603919842849258041366060391098853005407467067769606667993309196148319324569459595012,15603919830184277020749013202230339275805098037844148854134631242123026496647948506886,125340695066793525151401193858447634687305866902644775776476347858546198004332887116191495,172567327356313205476766298999658166137889852662438702782232,4722649634814009722272059883210698725146,88065599320100354073328947948655607023502211979058,169753145322505305724885686909534222248220511643390208743229,570911811031784087508575155484432190,38390554510805857811776840860051382527570394700452959809994417372517559707738970477990532342110397544921410115843630629500313095215012,10750195229504924530900638385899874640948467625,6277775275733387951613925712262623883757730664175192905642,2447293189861561212849220602577065442344032253613999,1897364677730344614825814695267908097228319914837076932445988397594891957716686782,11391878473582545399333566980061442949436405249464055786813942405065,169752217435575359617527655905181247054378686658786607536081,500313669666925972128464503626529142548865114562633695491164112243557953673173,317876188716927786628867845950215517285981263830,38803245692984348953718776250015560152553433,169752217435575359644756892615878868601145606380972607444960,572128881541229631833351255470569800365844945866642514863626743107073075787264683720190124385208519254537020462874094737659896,15761152383273608522389795118207768494154823460852043262863324600404311152849539945311224813998979340670975]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1455550580557999501989413709210228608117184787123333754536895178753387941094628621131529619254522897651475077581137174209915701291727179881096682448828634117781580080629316472169140744116228788256213093644163326785753054886894378028921954740126934887071283913257611670969420357442407041985316276061086368139849359147920461238400664796945797491066013329927876441693717785241176645220101967765734193628182157671072708220990721405887268655391304930017761126337405699691310900088342081712428310763623396404024182344114086309603552852867137303156902960208328498943522505540761473921811984738726722325547621607973525672755598058572556777001467591779755494000550278009170975283366324923275537945223197502390888809956361829650276631418784838901614007787644147237248436759941298984788711200648671954908200650899872778680670544495902274444320865166163209750970663386156831617735644513525851381111433070985128639370276450639242775396684580165522056216993948014099796323943867423931321244131215082490043847919744363321656177465358864266370817574726303011120378435245029799570138849332704452064651405926581059760026899794084786707797069522612743890307820192448387245214430822036414576489418516849327747955823871484348056739843773014069541526910338424047371176844651752247818252039689820979530565067590465405724624243047342287255773967202652749424935219131123666023072080183789016989490008883415241014219946334350798246788458611282032298083718072085202762561022413456450751044867038514406329170008999063545223962294381158489366149216489472798778126131087484052330910913256321768633801676578534256900250387287350427880356930663611603013242600581059374620693922694843936677525968839403701356608762463339124255190736197753395018565768727742956972519341133908146642346193859486533979344042167983734028876360931005434189726564432124414606321126041973804071176795735317318577279084086090116534504243260441644568564488122211487386724765563854868277284646933148671214908744068518472704491784099360158548204904569420590439475368654657196234951398903271085418572751935582343765463548123618351338737518274675611591894415915734667862553083101374921223612812665117837718437278364978119269232139000233540131976467268395763209731375658175439694995551476785306719571710191402106331342720352649728327438935611335171781915925209734956791842172032349592251403148889129932176523111193850496441589001546073161878673817400410375041841511168058422679193497086546409641192853052583470008627875021323289260556519191737713821872876888633502582598357979317046377138974790046949103590896083968236406508895365399244581049524600442788688063600224669252710399839354080636640760734359379192706053715459318816113865547657728354244929832096735486537682339830067840572821497066558522860164148992747475798538990008882747937274075157503249831580002486687127058842474857499936283141679811509297403559981382108722190646803511581680971446679618775235683828860814481397435139360209188574145921797992001186726332175393502889013862861108437650509471112103459975868711852)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [572063841086713341053975237310698368066108147806706585607767433112665663938567949905469536896907490339921539014401059163576546,570911811031784087796875900380322019,20721706229928632765812130540173531618869769052817365228,38803245692984348953718776664379711219472621,570911811031785120832558426624694510,22068054025910384210657657361930479,2513356830341779156663386094637692055063538621585649,297767842669851121237554199064190032114,5476859528357219325319462525171,570911811031785120832488057880516856,570911811031784087796805531636144379,138254397739697641925968771811755956476,1327740406029882977559794104517733696351095984615365001930184975,10125714474249002219938789415768442064013990160,317706100406807843828518506391665482017,69699441624735570963333232793894,8533845291507447745933613352,4763902791749539125270043695401,766335836032264533520930661510751968236310306984728885,20742921027254156996834281113885417201121845292173861949021885160382867973072430769195499982888574852605932964501829219096886,93308788477633953939726058558992305655103211231973549628697612923279675,38944762043685252480997029288188221,4736718648513749867438674265843366762828,69691377136631531492494957648287,169926009055266054118066406245569789486954799403510183957982791491977702336353131871191348141819890164698328738689541624911993278,8369173124109462811448023488,93308788478035688450790806127877797507416497667519973280950371412449730,164259753417111612857012236149168952490094292346775402027463,20742921027254156996834278106148655943231908534884696683713135547624656541792749526042985607896685787728501548827911290722762,21727341385343963118069960453452479015499539334551829340322952396419332513289170546831329525394029493599599023082100347686804608625160229482502645,2484485358531053692365139756712990047259309034153070819684886450702500646447142613941474252378494114290983649359528677282667055651320,29858252277920587064887309241850363,231022230199903825347975459955549237214180221769140087356298699339843337083874959333451016410601983]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 19843374168445320248065128924369442184175174619741809919405354387439926579472684887123839491855889208609898427729281258375526608466929463663474018829705262875139712098480841760616277746142753451227826032497728274922930956772836236567125084303094717864826159757061056028812920671878569281138755868465928492633259892292259272559712108242653911708681190136986450610685433755615646310869062297571008002863127630301713883168788649646869510835937510933279414224404401054205760377266345516686759411782994533893580001455412774769730729732520992980926443888886982515009604775068350700211437558716208470355014011366198524069275088427268659694629727682155201855439430356897150531466654244239148995035127464508237272978331186258824960647794018728687943209499310342106796044198063441991019092695118109376709351194952604312763318722454153671998168363111017832040305971380158057308305651394052635467539008724490496640145963850323959275951626880862898674308724370561063490125585082394645131590159597037192268363948302255304099822231436977580803691848092296054563758931872751073132430753626846760842320420741293196292373629719228103269113283982107643896425035561518772052331392253813729802988166536557244439668514153620684642835637018233107317195150076189118159568854341551462257706368671627270419478922575757738507270600339280126113912578813296712989156453902478645874896405033539254471787855925669257163480929364494828027158807894787483529225584016246985740707628318581756975394937817141598170737277204277856555247909581756611239199541485905610716253614146988673278936622695330869622917359883616373904738621568780082320426545841445401355126131023782319441950413805156709321101948758919769174297221734589909545566940618538894119120154278686462080108984824012311747732716229307315612292913317086216154288016920589333323241028404687927362725146857828365273774239130024981343898427041102155019824065408239299177400761720131293648008202537890004184063272563746042166928830906103186494655644067139255007111462379215392305890403967602168438311816902085254116553255657014875452623477773062311875694378288838907553245078615301688455193899435370499380829095374045925087539155439302652051126190239196705395066401837052180293061074767224114728753068102104301672480874084311116191702601597099267960872926872306291648583920229577797493519651366716471368154566833305547133119934224302450424522856305610389725760822081365836628860316262083669186453651725383750333516528998105508496958243716124937001500565541374013547059478776564901582532283955480749098010314103883889285716548630040919508182794700903420977946377430442325809170224458658995247193103088521160308167320021559633151374682811902796400993424041934297374292024569138684401611362488727780971489670309859756698394012987551820459634022732484437845524858870898614717197405711112604415380130905772772097493831980294515654480652841996337161538274681787183850152205690022484273363773249188677461)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [28200955834949338238780720845145876419779606481029963535556253423530353385454713963325063010817,1436889230426796464964228655250209252182439183258589765,1825312062106948383896520748993591165463585302149732760460077986434115177588128386201638771271,2532094851959735961527621839129474602445286491725469314481902076752347445019011996423912638875714937293908246470471031461,2532094851959735961527621839129474602445286503486487030343701355354187820525487945179867226725261510565611865239864842923,311810386104683416773501146569926064852002970294,25962128087993308903481781278218935,547040583465091171420362388112513722,2967429076082324603288062675563905038326461,5787361725185962923444386732569228795352118230907041454782,4446893415671782936603391171263,66777468166502003115732924734145,330331980851130362544312008465672575685,281812643986190080376190481306280532679,281812644075321763204737861099017476819,44461270376625900805450058683554517,36961719940942547579719688755392790588660438,7991961705168310958681955031,249905248999747462386396920533100567256,24130440885509397991140030107627313783273265906,69909260629505039908664060517110,1355845140935403475401934685164535746665208,2308629783298970550369242567064440167209721,1031694024579704052587260,70580937397031036222988394535678,8533844848983805534307719936,281811264752619217122040916552375868163,111085526832618237363735417769863255645050247288905900257188615,32453915544714886650755825289894665,22068044119972070678404813124147983,2579199288339713026758921670122583612676315926240021,3169205088866370713557492833046,13757311338027131986204800709333045023496250498891038497565,25962752021862662169265993644677946,6261846796260341797891015297524080474032497780054759115560185387670279167253307,2414407975773923857791826499897623221525547006925629,197679471065083730785768411406730410488587597486922,96083386888534760915270773686448251870842686098111041147584286976416595,65252272841234244674155075902292,11728929063541840933138914690895501290158063154910626165740672949085,38433064346607223384994553680562180223671136,1110815248703332489154766131246122229046114,4736724327786591513478630894235364531043,4736601011954457620413246537179756075876,554506273035526762797588609878530918,18912126404731985309052332577405966712415984487,6323361343667615016068510425922639121034888181542726200394312588198719210494825,6364974125737275523798856248660136337919657082281940778095992657451562991459179,117417871476646878067,68344497156847119125100475816823,727613090710916399471084909006790779224013267125506277731926657572819540871,5899091891696603292029542351202604261940489339982056604426963014767072531028873,27720473590398718814375408834622370603989104630609212833792433308513180555,774324109985994935184443336682681687486202372649155453937266621519493176215,317621480106083153355577228993096691204628625959580904959840841679519633101832858300611451963269904868203148956584845595163671298188614571,2480176932252467286317821517381621786849070605802413,8507020478871200896903879599,36348613619248818948144110744542128,29856945022911246220119567628671922,1867721901338764626735874401894755167005520572575909661090348064564297211169577909,36348544258338844324355649970379703,3644650234838350151290476469199,6446390438482355621961264585032730701403210751878248332894711751679474432842710,48990582713594545582213945547129894381760714594949055867222750185197587311766903770,2532094851960011214962633862243120319373324090106528421338721292073626004234576131219674074181590667981792396113673821174,1929983736365049399020297426993235219026891426926631900323137609883691891441547711704030148339116907515,1048517509090578806643708,69909257002873137182631265868797,21128818108098576999633332409962921161490486562594921471]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 158406781951732514408322840604722120083737552229938812797762607770415062967007745311344745030882252431531072652752492491873451770985126337270047041164819631269323599101230122594143797681277244781824818139628987298755805432237309648920432634999049762088782071492601654139951817612105040198525417065822109657042005982591532954461899818829925905916619906423202975497492452808208392493258755307267276075005514249090299337979452279972795821520081356287964124996444455715947476229380356084965401883506611496927921756864418819272735698444804106471486113850483290574581040941586700975075512737238588970370244974908786812467825288573130934887121332275336769323196300809425082511076929842759325077970880293640892950960160736444107950463324048591279628422658639620257475766099711489030227680235201989503741895917607718139328829798507531734787447459314428667344692759690742615900657416088383353243075379389926562007021042274533498425222363443826940245386263495367099185101708835746302765481793959311719740818043209944576065463127263730022329252526189527346836329510383272493633547048029707528172687702289063086730161978591690652391197235281519333632407919966284398473316262109915983359836187292750140102244536107744605199121351693933516507325844319825054372280428080798136924171321240370119777855176066818529633336073894596647271076797780622831654701485969405054400751056610734749811904104967997524450769128137519839642015941649174677573989842868553661032495957987875118838905520729585243948138162186842430512929709341395033452960069852332555400936203097264784531952129882388598427272893999342689202894058964950806265720084933444216648623038320102182696110319854762195634983204911554252407332244084025024198734896576979333722652920214495285209673907248420224155786738640572609914835576813715747972206093617403170174570654319298500694655959816311316679035932970069420730838014741302202520663501788160896770320943476862643451120217928072558075949639466687764430123591935325243427638097839379559784531243579604448289630475088846590523700549170885227070170837087835520776548201157177439010718785366501091664581980354658423906464223558704666213194012119107627315794208680311958938705404908035085792589495415003289798805065644348537675999121864476144514465230597459228673931609282248746566773722546835598386978257204908852854429479557271635317952005520676823332444323954927123132417838135816139564970514517740361793793919855946657343009117077840502867443914652934786235282202191952171138288823093046481381861665948755863846017540746463088624421024159189425886655610375296320628816382656544090258047916279162875379515245444265235214673347805755583716848188858096835220682937862890525145652185116051945658545774478566640009499771578541151758323627199707971089710525900627852882368214666178257054118301295387216990642951685293905961204042314535497580283863033060409949560370251883354853397250061828648649820609223885017531966579081376069077173435477651437730264847154774671352320687297451779026219112466639584031321698941846333350187899711142737051028563814174823536990603115968230514752301687625903614917099976574163213007442614662726200)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [29856964829951874786206165306416136,8533844848983537252933606668,567164734880621997902429308996132211,2532094851960011188082415746192829028585301549046858187484557669778882818764114956838751588522499514931753369126454795638,1860289495727353456247540686125900989048195636184328863237012600956585867963637112,15156421302885662503583893914915541620770381456776361191622695488377804867933109105182831700712612331363709,4736724327756878534389499069343697640831,5979603578744424709159994051716457572869716126194884809110648366147574628982144,68632568461392835252615982502975761000498363688875942297230718567657864110869984917225446512993082757,37731153547167944630403328558359593517514708330928909772782521312062596634853102494418286661540801212899764837804,559173310246336816682427498677543237856170599787096651823764800652159864506689679956838706311609567881767984840673850336321012,1229688496491355683993663452625163541352463625948074345496033410307212478601182862286066538416357523955197,38944762041269762133126399251488255]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1805653611661704766995139359642194914503743606424981722717647233964500724902177624921267427083150310335377549894782953094667871561616785653536408385371473031839823890506148626839341029297866829745497595192540546609060687017192871834662906329672319027325112698787750139131125228178528184842709208847250468658745453359060992567290829781449765128206523227093764573637669277524836416816903809962500610237368428272040661188209331829227442306724300951376066546649522239307289904100313437936511050848037980974495805675440241765377303711423622600997418592335557390511691832787793081565891283094113683753015213844493395204539574301101721776142298483059027484847858774286736281053549089645689087859844024337121413295542205624372767239533085043597912064638755184449301969306095560823034060820329819665919956781181657595331851392731082910739867523571075464492504191570258196172626478741281676104856467840418851715242495149835833210110257745539249391161640568038175928332701384015429002360310277888867316158863455328680660229116867904241378848193193706564418051737730911033186215428379664173027899844108746571326130091131859202171389993891211130151534674571748116509538585431496842642149595472223073505984843546413909022778031451960434199256231570411803596145209940737088976318820372374259162933037075426591869845432104676459774073954208863878863403657489358821267599522274705888960009684900713045397406446342033682103095891393175221169837898682005012598832776618745614321870693213361314465291727847365941507830226663997564324764764236382905632839297940795164176622331499813626534054315736680759706292835185295847229952090475629416167010519322337876839501201215891068270736648573620276008599238648013471494624412116850309161383880985931318913891333055082002646539525329191259835923169191585826913609438006136104567204317555829994348206925413082771798004250073366578814179794706631660126259584824774921693247533580016347027737335437033606539227917905825988184195087896327200695614614914566898144791199303020884870404492412019270034833545906456824568614750727015400467118069907485946534330890750778699958518145016481899362642728441564672146010763101600026552644279696784920486957519466249396003853353760611884612563035450915272851704490602064333374044471378504150140617828088860164636607696412810933970197515783007096703978878270664450812915933311113225747681701796479104539497006026076670965119544818559461295766862325488081835985176365067790002614897901803877944562308455123881586342029991470773037846622406729253481356490025325624668556942695490708867337029308919483562760946715533943040828334975037100350605613663973468916367019800679891393389316695924452065799916560970037981564088632726716062535600484618251615654697813546875523175309838080928791139527904464695740013314392712626306412649563923536546763375324)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [52304903301343184135639702465373843129061606626236064544767577849364481425795030661,70294111195807987918768516549939969547414223303519653089323699970498150566537504046878352169677341424284500922227245555334,368942857983489192260081709227332330963141422299552033128050189894711572945916129617329622537999573012596786553426851756362538631,3022381925430741795655898648171870689238612973829619707253457296032108150910737075867022423027334046284407004722809841913233420689033,3105562016254366241443251073696163200341706086090894204508571683450546790144905844558221655210458233627328741051651949068102645423754,3039017943595466684813369133276729191459231596281874606704480173515795878757570829605262269463958883752991351988578263344207265635979,3061199301148433203689996446749873861086723092884881139305844010160712849220015834589582064712792000377770481676269491918839058898572,5938895422371830357825208014894501080680628562167369541656222525513984326606478,373681307167777694217369038155311233776631427067040000907882552459238513657498009344204578798431452174384320361222219188687445647,6446390438482255245580077722627891051818805034780882681032489961945964530998928,52141868039476187049386016477283697636460519007896948041648152843174629136134151825,570245937173771771099259881100641728513734437912072039919176261530819565145156453443820373850379639308863339744121786688708242,581468334650777202305463063688986307269381297495881783104382842559657869317891458754460977077890771981025910128170703150751380,129533054806798143840349974362972399826415163467670866002955001559252075431075112678123775638737421469233553246,34401264525766285732600836907081598,3169280052007283877461758484410,309093609858366206241164775284359692681309386196956703427966562103558037722047362844310230293889625980539862329171902,8523184196511127948449645103055812249103338528121842413566450724872800542805076581732323456966622104017177257049169855,8577361955031170357366528783193509718085323169618732402734879628303638410240885246323018073067088863023286370535841728,3644646609242095474844290686913,570245947289005549329905091377901554222477794434886355869634754350606587283788850713277768056008914636571479679546221702258631,68632568485855173579911619055527334537561734505856887822452343545892553865018672109517745921324064717,3724005335744968292979558850510,5899091891696502915648355488797764612356067004938555597767658981011264188293071,1038482426398829167845328,294727508881296651633551658858110433758533492689,6099711192260994632350838488055051479995590767166329667412729911714295094288338,124843189705146140459372778211140217572481021530817232112338978365388363445912674924339155,34400957528725801118401359754043348,4437086614293658086721343987669,69691383182590831029883487756246,3169281252668782003083959246807,291121621600943313329644225852143149016,281815159470450015469990678557334183897,29856974733472189069246165207654362,68258453331946227218556260573340894532036417494677841151622975616655922865752861601087370307635221547228555399256061616092,126764632968600559581,69017936546041208619382311559134,362234994638950804198923845641690587104,570245937177465709180171863526792888523122901706298265475782397155939717579964011144649221921072487917287790201885221468610535,320710428232214065009620301541840440646056203705410687089148511158490102977615493266335887793792670669000185649770321170416961576679612393,4912451969686253803995791794156,8533844848983805534306934766,71879655309419665436081553274423114032011033526034920538723296012901328582309203521442302114597736080453431299718519037935,570896698239230686653231712162652144,583287600298283481161962311156102765693779973541570349110636738122163929548912333087181780911373901196639880807267042496454644,71879655310622155981475072200530939212745939348181596945431069989785673911367686666875868710603152475235855569708644409338,6447092650086196005125519594017523635878540964397198431661792145956250780278781,308777484752366421806617443591857924579420905471]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 15794583717764184977874666119125824989268085913003468203417491351649378872150085104367038215007049602855713027347048572922083476843872113229262070039407619976888817416697154495045812896882522233698143900176728753110090223788197862406162504843875086429657326968936663601393953355719851306606334260424520941135732585998823554779538284846192927893091085259154833607714078532801795020278519278758624085537012534345058416436847202584351621481728952066458118058132932857862772952276188278604863484675388923664468178456233690156484107554031286865113727330815158015284879320722915470057905672296202671715917412286002413247909166366490846327146800522749683451867002411708827713089356328848733083381696372219207833519921236665996224692604431972810164253328166373585215927083703635821777225871939916313307750813452148941727156391544052173118706237420302194492212367673350291543996567803962238851436095131713597606097079367512160900670806064960649467100234369712495865202503444769713296691845659402324432170755278263697574521473994658457376453337174803502332727670411194784300877756822162907425990092749426177142457927069417702322759039116086221618510251161822090722026981426792530965458911610148496636061174563721506485433324368489912725627475151510025083194411693659244012091574974703148686778945758974644461813154272935373368004813626204558843142766333382883426270135508220322847083613252617401768771060640700203535729957568269789016677717607363697591867948507447907527642477597874499978076455723725622422791666959879373713550063240462801481063948340502717941752080985508578683005250247893380130967525612099127598870751096084213136552840325591174145433423092844582975294186189771781581522730499239075454977993917048669947942568291364270351028131831518572685240683142489351728341013328613625421907047677098446952155797873607048176015506544786233063896415257386244193931492701923972766376564448122363145146136608013178151996579447957910907796611411170725255812673395347663196956294095719503901896712122069650549815175909729956321132452535730589264736521632288376196317940804028727790090985658310325705372333964763290905243473872884541074020107358121985411188550614058866409465210477928536441431524592807227464751226106815809715639070518460438227616386805978384425508285473324128344344854710294236428833522908749989393048584937518503335224311229517789607213088318227131115176792425056597804670631366022191033560550029336849165980261821134910154887394102345723299554275113220368041649647427432920679449600251582680601111656465840565884401345713469016535290991452991136847116568421943334337078088135138172900477046745723233772996099560257348103790024188394594024537721295711615375736450605373323918312859485282364156972705422296722891902032599851759558236747874733419196944506234994587333879513553184270483449991110927783977297039301462228817287468543868517472574494730840588348836213043942793202768261635009822128680386377585373530647077841872247752736846650811394584019669316191877325207010984360640466375182664543629191373830360385648442477779574790448952421208068499900993276)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [20743052159596560481224404805634615795769435603424577924147021542458354212456690033370163174772556954722784958691173076148225,536268514481856377415954998996639746,536268514481856377415954998996639747,4671454717468771147471214629913678313130221877581640258240257579214724065973776912941797794594474547917812489763316372950269140999,4333296491816152623456018421842570223630,1655301149071541764606493035640075980241341581257777169,35988370805846128430336235975744103204921372,1041729053478947349438498,1393966071032206892333433952576040139661355,766335836433808604888663175645287968881095190911393838,24309140885626566414948165253199162035877814320,2308629783948007657686096020698923003027505,1631361387635002802742304345586505555779840617553240114,68478272202872535618925587754364857364182986336723957383721719615731752403576950565411564795473758046274771459521611145268,3066742607706676500747843897178732103105768652508966572421727264145624441885880671749393614730594508518276537300132339123911972200501,25122755452487657525002450316256812415658492042789246906406242160446236647668455881870180212436645341546499407068523955720466945401790518,68942299779345924301988794939864223668061959156177411332768479680080203207449430340479537755590973976547640915706456940599,68258453331946227218556260373059515348868985168122064128152176056122750007247538870572456281078604083413107007895673872440,3044561250153709981871216583705587433478277155905960039820363427500707471423435666765073819481761391893497407612441110549280178937913,374358228479818908782695788229825696179903400085956956936248709626518864367127557036986321980460781612233596264233213914918264890,5659067615511247892756907320517750926884676383841122333970790072786814213503987355172660332261869281716358157974200492091,4595480546650427275224862441100752406701507813702418271978463081430122532711592722322174824606219137097600341504945085140869161021,205805612666778890196893795629874069671823734049144214926390207596346771795931217845116509160553995163818451769722108267121705415635498016830,310488127422570156375375178841757722678620016750244543772286678317675805117475269100594922244840984024656498713754015616072161800984043583,560908521613377895946661664026988291388115646718484655775098216783981253490022304167390151676678368613493009767325886811578432,2967432401262328458466435182585465026748482,766340221161711724669823952412954028898298909936590926,29856964829951874786206165037916239,36348613619257083251618719209005136,8774371986013142753427923983694227787110721865971059636074621095324867019098371299380089404341513441227319510487375964,40891863462119040783928672781082718,11010205320123730321662732990636512262117062784849701609567,206045024979896899937221063816768168033,169926009055266054117809516481526971557823245244348945558037078942237587411619524171737468188995582913061079813516811575123615843,570245937199630239542738556551972786551118030342338261404459658415492389997806893554970839082567248298198684985448140768387180,570245937173771771099259881100641728513734437912072039919176261530819565073315974728571358426252400455892329360559600094519413,4671454965465642123064655294171588789472865466401257746143847853337747098690158480051874495844193745199103788003351259200104800382,4671455213351541043196215639806535100056362377943050627012361526643633816712505523537515175797962394539444137138781721404096225408,69610099752657686901765122204668179750211723377938481435446320987624253982083017692407062391650044183049017418508664938626,69610099754912287781228002103442081123129486924219136682398308063503253314753938356517086497375195221498395373419322515587,163707095806919658788790017937275737327952018546822,4691530575880381931802841249019985698952,570245937198398024972006430608316128576324196540246876963405890262073576659747467759602035929781227800306608666839605219270798,38803199170247925010986973952662101699305621,20742921027254156996802919492373897895242095366741814643315073113066062686765490644920907345560346798997085537376525090922647,11419244798079120831318392230103680640200482968,7988605723606300655203000474,8690642722845804485101831023481422607774927420021320561905230971840844860333939726830834088549882995490605426007974046,20743132870912616713168175972702644783631801637946622201890186322030735490315031650390166967238242606875538671187109053833437,1419777488303412621428767402952464713391807654206100292794099579302243885771928169966790527882931884790843307186941640081504418767173,124841914813864230233617821654335801495213210595805493020130423494373358381565969476723024,36348613544293647100473243922866569,24665936467936823974012618985051144245982175626,20743132854905250697117831553108740889890508406730604500097726499126698220302109421230546755201312581711099774913692565610908,20743132854905250697117831553242256378907618945495905998551044841384111759397844211110069802620058617456390793575120494502301,38803245693227757678422257218138090881065374,298652467260156622977315474555640023863689060771,200602429868966107324317363068857245199511615283622,300828913386654388945368736851544405920930242984,175742733870562874466984505900795557499420914466087053504186290233766930484119875431462907904037750071683727811267127583717768588147315754748191285759]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 309124883678291046911291130081118356330392092659251501768111915954022260401453932878869505178133959281752853210550158124058373420370627324246305307200229329075659963506883236787160867047606785354922277145236745542633971579838841439485243495499802936366201499081195724986495908866948172445380829445341335797152601766746234224991636181951147953286212996316983700389494562162990149852063212734935037900928896259214478714606050885031540670097813888324226040413781062988302582227259153334143612452462906179225796834393784271825719737653499695288252722074069385414251532496547238930948835722287512624680201923496781061883104770963815020608902983543634380118298359530499617114364463600285158007370938978082783183426428329454670600225518144413933008086417520007988186199373932584367649294464188155174129391364532147729117796081252147569115600396445029714013467346103296854299435909827974979541254945557498870634276068859206852066020928943405752469796318764381576676249225347084877513632265219777598701537183840473695400008462936568390424554839226357764090842372236160870542396930530097632582302561453933799243436176447927127033628711628391543448006044888878167609504361946076896890825037310513209520910273866846627363786011235518271678072086563066526010656168089011703210946806008646017429337285398530113732787537297342547073005834413104134529267942790051280059222590664101578931180718675367361914091654058156994555739370983345583835696270740978448638199130567861585376170193599579711814614166142372865624569148601442649238895578780645306825706144207227840066168200602572451351331518957209518716965149155485603413913409776173258224167882100760443930896977095109655212920427157473280047674066499557438336696840871643005643304009781739621581622535069169605877285372738339386444381172080543208212717665577748021753141130764237192683353965479456516269731713807039020465846662811749474817545059036423976839114019321529742272453075780439020568074770100563511528637200513658309253963229119138807852521877883275537088985336475529276232994467811513172111429929455458098791691001479642254760667603044145969422773764433796672176707148756399936899100259705780670782911288884458413280862214520579617466064159629541751503692703581302551697662500876771306358006168853094797528207085912447523437462822106070662877695076923118748254736331947280932279031421341670001836242387173003866234667713278500011897846070331551211092461679199974039408058919036956702687907962761323174834227395335945527211996137390667395140646207560771284285862277220332199922205964994346597862100708127459847630750133689953685034249556464764041802688852556066458684909430234949209600058808542864591930197034287955300639816638976308487684683500234972363775681158285837098866023545761551917277113057518223509674818408939414234298982789666798681924305095253471943620753424191176608979632125525145268974099343436214164162752637203824962569979140969922945698485881925548772654439253689083366165810825415036698981286267196692134209973032864188636836514205253770283155821600524646771341999452318042229965472)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [38313243082525698025324901408893797280097190,38313243082525698008399644209923057177961383,38313243082525767351176026633343068502336424,21238955109477374686979474959413739976927691818550131381902024764078486232072621872205845836993781491124046180024905038406569,20991069220407744675732459816172916505052053476939197685845080544347537236090566674400194721198007714496139659764358044558252,20742921027254156996802919492373897895242095366755384360110369950872350426259719461318481312593027117946747169524561802797997,309093609858366206240697495525686715052951656010778772961151830895601401219169724168429839436374850614231430959571893,570911791224741243513593725497484215,319674165115393963422363126377976209876999171256108127790147528947800296403854712945906881156662935563302456021662892569635853081015067580,309096014802713979962236282764932702535063615732533787447831132123472807762246598404532585229695173521194575844189133,69610099752657686901765122204668179750211723377938481435446320987624253982083017692407062391650044183049017418508664939471,8136552010709007121179157022073153038640993586530400218137208095843639397922260202607820969340563869291762219894285264,2308629783948007657686391240668293463548881,395289105811129283441709362398062413874233561736141993093741826078237748628417605296524346076143099487035026923693011,454392115105721002260127922548277834581853170641840163095664266184606331285663421213645745458470472948244968909153236,464242616654819622063197682573313738033123105459456524762651339535667761728537723866499312022191701858446625906729941,40891843652658051479112226904384471,8580824120582029775240297430412593938893337805605426402505334469054941250739598241926626958305479547518806556695176152,69610099753709833978847799490762667057573346366202787217357248289701120337329447335658406974321781334325393797466971808731,575864912907257270497948746503931018493601944742106765989824066797076557756582106791977785061537643819441256944046135253771234,169926009055266054117809516481526971557823245244460108678024150596402654422446468127489082320045585949681833357109549458142634980,309093609858366206240897776904869578921010008483685509413641224038263456125803982643332452828167045911786992068305913,3039016589670109733454604370286327072746694148063462070872811227618740102743610519691312487761691696994871190996998765837096885265405,1368907736516462988607450436975265715807837272387039178605656481942753492198414278916765767573035294362462134811757037733264889006088140229813247]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 109501520519858929285890468166192597567216561724864296616615803988194598014879229202273168950225062598681471506091823714227923979341279962338060086815688701635966994902289529448562022753012994482002080254523924044878431044870881115521213140607354390755373135521363289877565277570355992909293806896676371774771294021484912588007176326823783812921137927150444145192731951669248912162493166539013441023819333889925305361516418199866055841724474990924197857204506396590660541151240813855770145144710833383582687333722068628644994384888268536633542826780727100687029842384362832500722632891526158140007179067277815381763195579716526864539552416136523738708050411445554100308624094289646250094547229349104536479662968621076745595146785403810524705841472200340897922150436428865495007953071720635359889012174929543227780664474508343070719097382092208032986279701237114155856636742093081682985255027179130636737562052059846158781538274229466831157308064854102353321528618161036471437468206121294790958516845645467240317080167035368595911249154507927126842044697018053688171883609184069076647490876071911800574883133426093019500586831607786002799233686729563412781900098564777713052884742918797803130943544379100457385850120548093584547907254636423160168010305884705376019962278857502580886363386574972819737353521342633596983347976504785508621954155756405944086338811722629058494464300768319280495942000606787690922742256943399280935884782095447131425575144431603560990012616258796079678030051090204231303348115823590527176413954917029234951189075269413518383921392111934264507328038717630045380854946560321111161329234830933544630319508423322190474787148592235678282785644429672916787090366616068864321822278379303577267038873076052142981829503741228569956836514686811018626337076982819858162058290203462496399659291667441565346869465060961217655118439881521461490742477825194964103726703906700149856402533178193252153824371276225086843074658368941801032930620861714058774080170839305277941159600288565823089164777713912653867614272672328062254152452861434129530661586401152705702376094711936429023807994067547495469572513723014802157993177726094011384803638299632985462880438783642669885095119315733209820068605569665793482744434270888800070380708625150623442395403325623900638219441671457234316943794359401169868326949171694423300937601842739379059240513706219446480289519150764847923519187741706856914843312643625899067783413413676506808602156011519838033735908242636077216138058047151466862646448694831238947715899859841460706177653776328794744267682474165118504254233052485265064504340448782944972034604237182889589222929548135747988443545660118967622411183097569099417807698884825519329475571476695487115428556626536296696546326488702007808129184306734479903713269764665766504845738690503664572061573513132041984095882855639639752997352446483786375943095016969420701274372181894875499282869970977757314596329254317)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [37731153547163843535241393496787892027427179285481205885507866897852108086211350774987706828789465193539895928198]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 391 s10 9216 (Replay.Compact.unpack 391 9216 4037450137199361167159684781922099917948671502930688937821860101783101739142831393721185083382086191667750887360046042709422942308791624051848163222883658991394709217948646786232493001813416357705439120109303755709451764582793891096383587263701205186797877078174165209403975853936535696811644701706704100702439607851474472426060467845049522014676377874822712538994810013439118783532047243196321082350989079117330206787742200769865488292655275794277463698132653249268221572615776397083684096840201597471950601276302348932405857959415819527123987468499803005415683966302122530577617764646620199178804700858595793225667335820684563149186431851283893847151248549713494432631885641240154260439144498525751179193475180211567622578130556257432676417059552481728961734038895926729670658297685951668007710169017838625347784702765965931640653746596205983149959662021757832882527525946789580836400828893580782207471101754882276418658147273834197773351117119978270018878839039982412517207200463859223941040467910107753028819132452308957884502958745042332908442858272995956430457173881670814436206699383670312082209933839686496275766002840573963392898138050074474349410776035465554608841773156604159850536620414858579083141605302791990520853103329308838300298004916472612920538096057142371606816935216069243503904305639005764727477035331685871967387580034199157108373780931967780524872302451885447475661198286565722351643534492110965986372426959113791723934779108164541201693678839327774714567922176678481381471037376003381401997532859111866762803083438873495631888960335271699277399262090200707324134312249674564010223547465306495603972298580751356728967374181928620521680644902383121058722475145494219795516462490747874022693627715536422710413215912583553783989500062435559202149947890765269582469974862299662928198220093525726176001931148334875553335274787287164182057883825631428836459523141588527994968539827820560044878927992839819410340992793775691272050767303775941149096398306437272213214484443607705109160819776900442519122082652989553596567241018788931698009318579610472563234592799685166878928936810520746560526382877075720746889334063227632431520758238608063386380498116020518915121478353775402326389494512356826689660787238300195074645105004056790503893035932720249687363667441080895401813944494591393570783230981086764174232867924883702882986237919702)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503058265626703380865602419638190056581934009883742699412508556571182680 := by
  have h := step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))) 9606
  rw [show get s11 9606 = 3618503058265626703380865602419638190056581934009883742699412508556571182680 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503058265626703380865602419638190056581934009883742699412508556571182680)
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
    (b53 : f 53 = false)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b77 : f 77 = true)
    (b79 : f 79 = false)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b100 : f 100 = true)
    (b102 : f 102 = false)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503058265626703380865602419638190056581934009883742699412508556571182680 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503058265626703380865602419638190056581934009883742699412508556571182680 : Nat).testBit z.val → z.val=3 ∨ z.val=4 ∨ z.val=6 ∨ z.val=9 ∨ z.val=10 ∨ z.val=19 ∨ z.val=25 ∨ z.val=27 ∨ z.val=34 ∨ z.val=40 ∨ z.val=45 ∨ z.val=53 ∨ z.val=66 ∨ z.val=99 ∨ z.val=103 ∨ z.val=106 ∨ z.val=123 ∨ z.val=131 ∨ z.val=155 ∨ z.val=158 ∨ z.val=169 ∨ z.val=173 ∨ z.val=181 ∨ z.val=201 ∨ z.val=204 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b5,b9,b12,b13,b17,b20,b22,b26,b33,b49,b51,b53,b61,b65,b77,b79,b84,b86,b90,b100,b102,b112,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have b53 : plus l z d 53 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 53 = true ↔ (∃ i,(z i).2.val=52 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j15.mp (eq.mp a))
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
  have b100 : plus l z d 100 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 100 = true ↔ (∃ i,(z i).2.val=35 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j12.mpr trivial)
  have b102 : plus l z d 102 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j14.mp (eq.mp a))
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
  exact block27 (plus l z d) result b1 b2 b3 b4 b5 b9 b12 b13 b17 b20 b22 b26 b33 b49 b51 b53 b61 b65 b77 b79 b84 b86 b90 b100 b102 b112 b113 b125
