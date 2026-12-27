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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4588025) (leaf 4522433))) (.fork (leaf 4489617) (.fork (leaf 39729766433) (leaf 138003676356763)))) (.fork (.fork (leaf 70926889590849) (.fork (leaf 85214231748627) (leaf 16084282273381965851))) (.fork (leaf 128108474212521) (.fork (leaf 56007327) (leaf 136902151184565))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 44562194537) (.fork (leaf 68723570810925) (leaf 442166977231))) (.fork (leaf 56628540203047) (.fork (leaf 4522485) (leaf 1030024147065341137164166103072)))) (.fork (.fork (leaf 57842559) (.fork (leaf 130303738880045) (leaf 55597677))) (.fork (.fork (leaf 42548682827) (leaf 53418339)) (.fork (leaf 130306960629837) (leaf 97318524526761))))) :=
  ⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 7 14 5 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 28 10 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(monoC true 16 5 (by decide))⟩⟩,⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(monoC true 4 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 107211444477955) (.fork (leaf 139104396091565) (leaf 86322065858587))) (.fork (leaf 9328181252) (.fork (leaf 792339658304644127970357018656) (leaf 1188499817268455153417691201632)))) (.fork (.fork (leaf 54516201) (.fork (leaf 931005867666333557036501762136) (leaf 138005018271867))) (.fork (.fork (leaf 130303738617901) (leaf 125908377247941)) (.fork (leaf 1198399711211152762293703704676) (leaf 1000319630567095617528907464724))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 10 5 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 41206341687) (.fork (leaf 141304358904001) (leaf 56318661))) (.fork (leaf 103915996946589) (.fork (leaf 689) (leaf 787387293610796814962434359326)))) (.fork (.fork (leaf 62127843434513) (.fork (leaf 124806583574659) (leaf 475457037097))) (.fork (.fork (leaf 54225993848) (leaf 135804115935383)) (.fork (leaf 55794309) (leaf 4407735))))) :=
  ⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(monoC true 20 5 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 11 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 43219853397) (.fork (leaf 1183547452574598831010953281630) (leaf 440421933773))) (.fork (leaf 4489677) (.fork (leaf 38118957065) (leaf 99509627953189)))) (.fork (.fork (leaf 4473219) (.fork (leaf 34636831121435) (leaf 4538825))) (.fork (leaf 120409073868827) (.fork (leaf 56728311) (leaf 125909316427875))))) :=
  ⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(incC true 6 13 3 (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54860307) (.fork (leaf 95119231787051) (leaf 123709085524113))) (.fork (leaf 137997098901563) (.fork (leaf 1247920940039696207939779362936) (leaf 139105066770555)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 130307766132963) (leaf 85222285795459))) (.fork (.fork (leaf 452503003883) (leaf 99516876496949)) (.fork (leaf 911196409186092210184163819568) (leaf 467537224469))))) :=
  ⟨⟨⟨(monoC true 12 4 (by decide)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(incC true 24 49 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70926621089857) (.fork (leaf 85218258280467) (leaf 460020114175))) (.fork (leaf 673) (.fork (leaf 69823350956079) (leaf 54139323)))) (.fork (.fork (leaf 140204444672183) (.fork (leaf 4522401) (leaf 4506029))) (.fork (.fork (leaf 69827243663423) (leaf 113812943986823)) (.fork (leaf 455724622579) (leaf 1084509830362490931464203583542))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(incC true 19 38 6 (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(monoC true 8 4 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42817151055) (.fork (leaf 53598585) (leaf 1138971334737397541162416439372))) (.fork (leaf 4506097) (.fork (leaf 470893077275) (leaf 132503030833321)))) (.fork (.fork (leaf 107213323526147) (.fork (leaf 141304358510783) (leaf 4563499))) (.fork (.fork (leaf 54696447) (leaf 132505178579145)) (.fork (leaf 51809779796) (leaf 4588005))))) :=
  ⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),⟨(monoC true 5 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55450203) (.fork (leaf 42145980485) (leaf 114912723574861))) (.fork (leaf 57285435) (.fork (leaf 4407727) (leaf 141304224686273)))) (.fork (.fork (leaf 62125695672337) (.fork (leaf 56367819) (leaf 54352341))) (.fork (leaf 62127843418129) (.fork (leaf 1242968575382764907675556429942) (leaf 476933612333))))) :=
  ⟨⟨⟨(monoC true 15 7 (by decide)),⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 25 9 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),⟨(monoC true 20 8 (by decide)),(monoC true 9 6 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(incC true 30 61 11 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578889951) (.fork (leaf 96214717030447) (leaf 70927023808577))) (.fork (leaf 128108608430249) (.fork (leaf 106115288719541) (leaf 43756789853)))) (.fork (.fork (leaf 94018647187587) (.fork (leaf 139104664330421) (leaf 123708011454609))) (.fork (.fork (leaf 4571523) (leaf 4538779)) (.fork (leaf 1109271653573455062324326170688) (leaf 48453926946))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bothC h 45 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (missingC h 16 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 129207851573347) (.fork (leaf 450892194535) (leaf 137996964618299))) (.fork (leaf 58384741) (.fork (leaf 4571561) (leaf 841863304062557166928214507540)))) (.fork (.fork (leaf 139105067229307) (.fork (leaf 4571585) (leaf 49796268086))) (.fork (.fork (leaf 4506083) (leaf 4538769)) (.fork (leaf 55220799) (leaf 134702591025205))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(endC h 49 true (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 40132468775) (.fork (leaf 138003407790235) (leaf 112706183635021))) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 70926889525313) (leaf 85216110829595)))) (.fork (.fork (leaf 136905372803241) (.fork (leaf 136901614280873) (leaf 4424109))) (.fork (.fork (leaf 4440533) (leaf 55614063)) (.fork (leaf 42682916941) (leaf 140202833862871))))) :=
  ⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(monoC true 16 6 (by decide))⟩,⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53565813) (.fork (leaf 4424177) (leaf 57465681))) (.fork (leaf 132503030849709) (.fork (leaf 67626206978075) (leaf 123709622493337)))) (.fork (.fork (leaf 107211712913411) (.fork (leaf 1129066605497276867736515969096) (leaf 130307497500845))) (.fork (.fork (leaf 120407060602907) (leaf 56548065)) (.fork (leaf 792339658304644129070137147440) (leaf 4489697))))) :=
  ⟨⟨⟨(monoC true 5 2 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(monoC true 26 9 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(monoC true 21 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54663675) (.fork (leaf 58384665) (leaf 130303739125805))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 51407077454) (leaf 4473237)))) (.fork (.fork (leaf 453979579121) (.fork (leaf 42334217707533) (leaf 623))) (.fork (.fork (leaf 53205321) (leaf 141304224751841)) (.fork (leaf 16516610251866202171) (leaf 106115691372719))))) :=
  ⟨⟨⟨(monoC true 11 3 (by decide)),⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42686259806) (.fork (leaf 70927023349823) (leaf 113811198697607))) (.fork (leaf 100617059377319) (.fork (leaf 58203051) (leaf 141304358985951)))) (.fork (.fork (leaf 4522423) (.fork (leaf 55528894341157) (leaf 4587981))) (.fork (.fork (leaf 136905641205941) (leaf 57662313)) (.fork (leaf 575) (leaf 4530727))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(monoC true 27 10 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140203907735727) (.fork (leaf 4440475) (leaf 464852542219))) (.fork (leaf 99515801968661) (.fork (leaf 48051224604) (leaf 990414902064898750246514917392)))) (.fork (.fork (leaf 137997233119323) (.fork (leaf 1049843277800734667185862017064) (leaf 58384725))) (.fork (.fork (leaf 140204578660475) (leaf 70926889607261)) (.fork (leaf 117111747322053) (leaf 50601672770))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 41 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (missingC h 32 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 4972718) (leaf 139103322218653))) (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4571549) (leaf 57105189)))) (.fork (.fork (leaf 66526426865689) (.fork (leaf 141304358969569) (leaf 35737416622125))) (.fork (leaf 85218258542619) (.fork (leaf 68727060930605) (leaf 56187573))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(monoC true 24 9 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(monoC true 19 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138001260109979) (.fork (leaf 45636067449) (leaf 69823216672815))) (.fork (leaf 443643552467) (.fork (leaf 1143928535577249675705230868558) (leaf 136905775308983)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 58022805) (leaf 693292364427837485998026178580))) (.fork (.fork (leaf 53823291506) (leaf 1005271995260933923337441165334)) (.fork (leaf 641) (leaf 128106594902153))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 8 16 5 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),⟨(monoC true 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123709890896077) (.fork (leaf 69827109511271) (leaf 4588017))) (.fork (leaf 132503030833297) (.fork (leaf 4522497) (leaf 4432411)))) (.fork (.fork (leaf 4456905) (.fork (leaf 120406926319643) (leaf 464449839883))) (.fork (.fork (leaf 129207986053219) (leaf 448207512287)) (.fork (leaf 123709085556881) (leaf 137997098901619))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(incC true 11 22 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4588027) (.fork (leaf 70927023825015) (leaf 52212482138))) (.fork (leaf 110511187435657) (.fork (leaf 121509793800269) (leaf 68727597867061)))) (.fork (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 4506031) (leaf 76425118900227))) (.fork (.fork (leaf 69826572574823) (leaf 16516663028424859803)) (.fork (leaf 138004481728715) (leaf 1188499817268455153417153937504))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (missingC h 44 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132505178595533) (.fork (leaf 931005867408065628105368862776) (leaf 58399683))) (.fork (leaf 140204578824383) (.fork (leaf 132506789388457) (leaf 136901614297269)))) (.fork (.fork (leaf 655) (.fork (leaf 67623924883483) (leaf 112711552868493))) (.fork (leaf 53959077) (.fork (leaf 583) (leaf 88521223397517))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(monoC true 31 11 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 7 4 (by decide)),⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56908557) (.fork (leaf 4424129) (leaf 133605897822307))) (.fork (leaf 55073325) (.fork (leaf 4497955) (leaf 58384761)))) (.fork (.fork (leaf 4555177) (.fork (leaf 140204713140347) (leaf 4555201))) (.fork (.fork (leaf 4506001) (leaf 101716973494325)) (.fork (leaf 593) (leaf 105015105871919))))) :=
  ⟨⟨⟨(monoC true 23 8 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 13 6 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(endC h 59 true (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 16079778123998781467) (leaf 101716973658265))) (.fork (leaf 665) (.fork (leaf 35738356211759) (leaf 141302345244833)))) (.fork (.fork (leaf 473846227747) (.fork (leaf 1059748007188411278803332268172) (leaf 52883652708))) (.fork (.fork (leaf 455456154355) (leaf 635)) (.fork (leaf 35737953558581) (leaf 121509793341517))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 28 56 10 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (missingC h 49 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68727329169461) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295))) (.fork (leaf 106114751783085) (.fork (leaf 123709622493385) (leaf 1129071441495703231432567619656)))) (.fork (.fork (leaf 69826572574767) (.fork (leaf 16516663028425121947) (leaf 132507057627309))) (.fork (.fork (leaf 86322065793051) (leaf 56531679)) (.fork (leaf 792339658304644129070137081888) (leaf 54532587))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 8 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(monoC true 21 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 10 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1044890913106887354177939357734) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068))) (.fork (leaf 55401045) (.fork (leaf 4522421) (leaf 615)))) (.fork (.fork (leaf 139103053652125) (.fork (leaf 434515632827) (leaf 35736342732817))) (.fork (leaf 114912724033613) (.fork (leaf 141304358772929) (leaf 68726792233005))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 15 4 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16516627844052246619) (.fork (leaf 139100905971885) (leaf 124801482793059))) (.fork (leaf 5014110) (.fork (leaf 54303183) (leaf 4407759)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 58186665) (leaf 105015105904807))) (.fork (.fork (leaf 141304358985975) (leaf 54494462076)) (.fork (leaf 4407703) (leaf 645))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53778831) (.fork (leaf 4506061) (leaf 123705863938193))) (.fork (leaf 57645927) (.fork (leaf 68725718556749) (leaf 569)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 464718308107) (leaf 129208120270947))) (.fork (.fork (leaf 54876693) (leaf 137997233119347)) (.fork (leaf 1247920940039705215139034103928) (leaf 128104447402121))))) :=
  ⟨⟨⟨(monoC true 6 4 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 27 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578857083) (.fork (leaf 124808194449539) (leaf 134705812644067))) (.fork (leaf 98416693764227) (.fork (leaf 55253571) (leaf 40669405231)))) (.fork (.fork (leaf 139103322218701) (.fork (leaf 35736342749201) (leaf 911196408632676376074215096368))) (.fork (.fork (leaf 4522397) (leaf 57088803)) (.fork (leaf 105015105675311) (leaf 123710025179351))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),⟨(monoC true 14 6 (by decide)),(carry (bothC h 22 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56171187) (.fork (leaf 138001394393243) (leaf 45501833335))) (.fork (leaf 69823350956063) (.fork (leaf 443509318355) (leaf 58006419)))) (.fork (.fork (leaf 4555181) (.fork (leaf 4440573) (leaf 1084509830362490931464203714614))) (.fork (.fork (leaf 639) (leaf 35737953542169)) (.fork (leaf 1138976170883411369896697167948) (leaf 4530727))))) :=
  ⟨⟨⟨(monoC true 19 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel)),(carry (bothC h 58 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel)),⟨(incC true 8 16 4 (by decide +kernel)),(monoC true 29 9 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106114751766673) (.fork (leaf 136904298930377) (leaf 955748349207967563039883952259))) (.fork (leaf 46843117578) (.fork (leaf 4588001) (leaf 448073278175)))) (.fork (.fork (leaf 114912724066449) (.fork (leaf 58384685) (leaf 130304007577645))) (.fork (.fork (leaf 4522491) (leaf 51944013910)) (.fork (leaf 454248047345) (leaf 629))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),(incC true 11 22 5 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)),⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 110512261111943) (.fork (leaf 436126442177) (leaf 141304224555201))) (.fork (leaf 123709622509769) (.fork (leaf 138004616012003) (leaf 461765157637)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 124802288115811) (leaf 1188499817268446144018875940960))) (.fork (.fork (leaf 114912858317001) (leaf 931005867666333555936184696888)) (.fork (leaf 58383297) (leaf 85214231765019))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel)),⟨(incC true 3 7 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),(incC true 20 41 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55958169) (.fork (leaf 101717107974313) (leaf 653))) (.fork (leaf 67624193450011) (.fork (leaf 4456927) (leaf 111610833232003)))) (.fork (.fork (leaf 53942691) (.fork (leaf 134705544077493) (leaf 4596271))) (.fork (.fork (leaf 4571547) (leaf 56892171)) (.fork (leaf 1109271653573455062324326301760) (leaf 129207851311203))))) :=
  ⟨⟨⟨(monoC true 18 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 7 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel)),(monoC true 23 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55056939) (.fork (leaf 4456953) (leaf 1049843277800734667185996464168))) (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 139105067163771) (leaf 95115071070253)))) (.fork (.fork (leaf 4596271) (.fork (leaf 61029942616163) (leaf 4571537))) (.fork (leaf 452368769771) (.fork (leaf 599) (leaf 123709890928845))))) :=
  ⟨⟨⟨(monoC true 13 5 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 14 28 4 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 18144022437905) (.fork (leaf 911196409186092209084383756336) (leaf 85218258313243))) (.fork (leaf 132506789159081) (.fork (leaf 56138415) (leaf 69823350956087)))) (.fork (.fork (leaf 54122937) (.fork (leaf 473980461859) (leaf 4440493))) (.fork (.fork (leaf 455590388467) (leaf 5218380)) (.fork (leaf 53582199) (leaf 1138976170883411369896696709196))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel)),⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 8 3 (by decide)),⟨(incC true 28 56 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 6 (by decide +kernel)),(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4456945) (.fork (leaf 470758843163) (leaf 106114751766697))) (.fork (leaf 1267728283084220674327277207680) (.fork (leaf 89620063739907) (leaf 1129071441495734758279361364040)))) (.fork (.fork (leaf 139104127393965) (.fork (leaf 463241732871) (leaf 125909315919971))) (.fork (.fork (leaf 46440415236) (leaf 792339655980340863884071403552)) (.fork (leaf 4522465) (leaf 54680061))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),⟨(incC true 26 52 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel)),⟨(incC true 21 42 8 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407803) (.fork (leaf 4268551) (leaf 4506085))) (.fork (leaf 55433817) (.fork (leaf 41877512257) (leaf 35736342700049)))) (.fork (.fork (leaf 57269049) (.fork (leaf 141304224751809) (leaf 35737416605713))) (.fork (.fork (leaf 16512106102483017787) (leaf 56351433)) (.fork (leaf 5218911) (leaf 54335955))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 15 6 (by decide)),⟨(carry (bothC h 31 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 25 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506063) (.fork (leaf 96218610196615) (leaf 476799378221))) (.fork (leaf 141304358985919) (.fork (leaf 70927023808625) (leaf 4522391)))) (.fork (.fork (leaf 55827081) (.fork (leaf 43488321625) (leaf 85221614641283))) (.fork (leaf 440690401997) (.fork (leaf 136905641074869) (leaf 472369652513))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 17 8 (by decide)),⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 6 13 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68725718491165) (.fork (leaf 38655893521) (leaf 4538755))) (.fork (leaf 132507191861423) (.fork (leaf 1109271653573446052925511303232) (leaf 48185458718)))) (.fork (.fork (leaf 127008828055651) (.fork (leaf 55024167) (leaf 137997233119291))) (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 4571563)) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel)),⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel)),⟨(monoC true 13 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 125907840344261) (.fork (leaf 452771472107) (leaf 467805692693))) (.fork (leaf 141304358969537) (.fork (leaf 62129722466349) (leaf 460288582399)))) (.fork (.fork (leaf 138001260044443) (.fork (leaf 681) (leaf 124805778268291))) (.fork (.fork (leaf 475322802985) (leaf 4522493)) (.fork (leaf 55777923) (leaf 53746059))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel)),⟨(incC true 14 28 7 (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 29 59 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(monoC true 6 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69827109511255) (.fork (leaf 138005152948451) (leaf 99513654485043))) (.fork (leaf 4440451) (.fork (leaf 4473289) (leaf 102814740209691)))) (.fork (.fork (leaf 56711925) (.fork (leaf 46732801155093) (leaf 47245819920))) (.fork (.fork (leaf 133606032564323) (leaf 132505178579089)) (.fork (leaf 4506023) (leaf 58384695))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 22 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304224768245) (.fork (leaf 1158778375661147563935220793428) (leaf 70927023825007))) (.fork (leaf 66528037642343) (.fork (leaf 42414448713) (leaf 110512261177481)))) (.fork (.fork (leaf 53401953) (.fork (leaf 66528306044981) (leaf 141303956119745))) (.fork (leaf 80823165411331) (.fork (leaf 62129856897103) (leaf 16512158879041675419))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 4 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138004481728683) (.fork (leaf 56498907) (leaf 140200551833775))) (.fork (leaf 133) (.fork (leaf 1188499817268455153417690808416) (leaf 54483429)))) (.fork (.fork (leaf 931005867666333557036501631032) (.fork (leaf 4522487) (leaf 478410187567))) (.fork (.fork (leaf 140204578693311) (leaf 70926889590897)) (.fork (leaf 85216110813211) (leaf 16084264681195659291))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel)),⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136904835899593) (.fork (leaf 55990941) (leaf 106115288703145))) (.fork (leaf 44025258081) (.fork (leaf 35738221977645) (leaf 112711552966797)))) (.fork (.fork (leaf 442032743119) (.fork (leaf 57826173) (leaf 18143619719177))) (.fork (.fork (leaf 134702322573365) (leaf 39192829977)) (.fork (leaf 134702322065461) (leaf 91818415939715))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 47 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 7 14 4 (by decide +kernel)),⟨(monoC true 28 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 121506840682651) (.fork (leaf 4456897) (leaf 1193447346517305449837751713954))) (.fork (leaf 4424081) (.fork (leaf 451160662759) (leaf 139105066262651)))) (.fork (.fork (leaf 4522489) (.fork (leaf 4456873) (leaf 58384765))) (.fork (.fork (leaf 470624609051) (leaf 97318524526737)) (.fork (leaf 136904298930389) (leaf 89619526868995))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),⟨(incC true 13 26 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(incC true 26 52 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 62129856700463) (leaf 16512158879041937563))) (.fork (leaf 139104127590573) (.fork (leaf 102814874558491) (leaf 463107498759)))) (.fork (.fork (leaf 792339658304644129070137147424) (.fork (leaf 4456929) (leaf 4505999))) (.fork (.fork (leaf 58384657) (leaf 138004481400955)) (.fork (leaf 4440549) (leaf 55417431))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 7 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4555189) (.fork (leaf 41743278143) (leaf 57252663))) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 16512123694669062235) (leaf 56335047)))) (.fork (.fork (leaf 5014111) (.fork (leaf 54319569) (leaf 125906229502117))) (.fork (.fork (leaf 476665144109) (leaf 141304358985967)) (.fork (leaf 54628696190) (leaf 55810695))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel)),⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4473271) (.fork (leaf 440556167885) (leaf 4538829))) (.fork (leaf 66528440148023) (.fork (leaf 827006209981051255601953849358) (leaf 139104933028021)))) (.fork (.fork (leaf 123708011454621) (.fork (leaf 472235418401) (leaf 38521659407))) (.fork (.fork (leaf 99513654517813) (leaf 4505987)) (.fork (leaf 1134023806189564056888371396682) (leaf 112705109844037))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel)),⟨(incC true 6 13 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel)),⟨(incC true 27 55 9 (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140203907735759) (.fork (leaf 4407707) (leaf 133606166782051))) (.fork (leaf 54893079) (.fork (leaf 4243755) (leaf 132506252353681)))) (.fork (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 58384719) (leaf 4506027))) (.fork (.fork (leaf 140204578791547) (leaf 124808731320451)) (.fork (leaf 50467438656) (leaf 452637237995))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 12 6 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(endC h 38 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 134702322327605) (.fork (leaf 4972590) (leaf 123709890863261))) (.fork (leaf 432904823479) (.fork (leaf 911196409186092210184164016176) (leaf 4538781)))) (.fork (.fork (leaf 467671458581) (.fork (leaf 62129722662957) (leaf 460154348287))) (.fork (leaf 138001528610971) (.fork (leaf 679) (leaf 96216999387271))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 1 2 2 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 24 49 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54155709) (.fork (leaf 1143923699357457876775989264462) (leaf 4571553))) (.fork (leaf 4571565) (.fork (leaf 4465183) (leaf 53689057392)))) (.fork (.fork (leaf 455858856691) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169))) (.fork (.fork (leaf 66524816023605) (leaf 1138976170883411369896697168012)) (.fork (leaf 4555249) (leaf 132504104607917))))) :=
  ⟨⟨⟨(monoC true 8 5 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 16 32 8 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123709622395033) (.fork (leaf 4407683) (leaf 102814740275227))) (.fork (leaf 56695539) (.fork (leaf 127008962797667) (leaf 54712833)))) (.fork (.fork (leaf 132506252353741) (.fork (leaf 137997233135739) (leaf 4555259))) (.fork (.fork (leaf 53385567) (leaf 141303956250849)) (.fork (leaf 136904298930391) (leaf 1188499817268455151218130681952))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 22 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 4 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123709085573325) (.fork (leaf 931005867666333557035696324664) (leaf 127004935774343))) (.fork (leaf 478275953455) (.fork (leaf 48934106603545) (leaf 140204578824415)))) (.fork (.fork (leaf 70927023743041) (.fork (leaf 85214097530899) (leaf 132506789388489))) (.fork (.fork (leaf 55974555) (leaf 43891023967)) (.fork (leaf 95118293082253) (leaf 441898509007))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 31 62 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 18 6 (by decide)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1238016210762704572061983604852) (.fork (leaf 57809787) (leaf 39058595863))) (.fork (leaf 88521223397525) (.fork (leaf 47830836387863) (leaf 1109252612881106658073752371264)))) (.fork (.fork (leaf 881482221023039860632889884708) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168))) (.fork (leaf 451026428647) (.fork (leaf 4473337) (leaf 1049828770395719859609753681960))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel)),⟨(monoC true 28 8 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 13 26 5 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384753) (.fork (leaf 4407723) (leaf 139105067032699))) (.fork (leaf 124807791796355) (.fork (leaf 50064736314) (leaf 85222151577731)))) (.fork (.fork (leaf 55237185) (.fork (leaf 134702859460661) (leaf 52642485))) (.fork (.fork (leaf 35736342749209) (leaf 911196409186092210183895384112)) (.fork (leaf 4440477) (leaf 57072417))))) :=
  ⟨⟨⟨(endC h 55 true (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 14 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 85216110796819) (.fork (leaf 136904835670185) (leaf 56154801))) (.fork (leaf 45099130993) (.fork (leaf 35738356146207) (leaf 62127843434573)))) (.fork (.fork (leaf 57990033) (.fork (leaf 4489645) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 61027123585067) (leaf 4522453)) (.fork (leaf 66528037642341) (leaf 53286355050))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩,⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 29 8 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55630449) (.fork (leaf 1084509830141125496230477217846) (leaf 66524279136309))) (.fork (leaf 140202833862863) (.fork (leaf 4489713) (leaf 97318390276241)))) (.fork (.fork (leaf 67626072694811) (.fork (leaf 107212249784323) (leaf 46574649350))) (.fork (.fork (leaf 4538849) (leaf 447939044063)) (.fork (leaf 123709085556937) (leaf 4440571))))) :=
  ⟨⟨⟨(monoC true 16 7 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4555237) (.fork (leaf 454113813233) (leaf 625))) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 53221707) (leaf 130306155323469)))) (.fork (.fork (leaf 141304224686305) (.fork (leaf 62126769446957) (leaf 461630923525))) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 140200686117047) (leaf 4260159))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel)),⟨(incC true 15 31 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel)),⟨(monoC true 3 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 985462537371051437238592258062) (.fork (leaf 58219437) (leaf 105015105904783))) (.fork (leaf 140204578889967) (.fork (leaf 4571575) (leaf 649)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 139104664461493) (leaf 577))) (.fork (.fork (leaf 4563499) (leaf 34636696870927)) (.fork (leaf 4407755) (leaf 70926084202601))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel)),⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522395) (.fork (leaf 56875785) (leaf 1109271653573455062323789299776))) (.fork (leaf 133606435217507) (.fork (leaf 990414902064898750246649167888) (leaf 55040553)))) (.fork (.fork (leaf 137996964618331) (.fork (leaf 1247920940039705221737177874552) (leaf 1049843277800703140339202981928))) (.fork (.fork (leaf 138005018534011) (leaf 97318389293101)) (.fork (leaf 117110136348821) (leaf 4440501))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),⟨(monoC true 23 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 121510330736797) (.fork (leaf 53025075) (leaf 35736342732825))) (.fork (leaf 141304358904033) (.fork (leaf 62125695688749) (leaf 86322064891931)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 46173003905) (leaf 443777786579))) (.fork (.fork (leaf 124806046703747) (leaf 58039191)) (.fork (leaf 4555261) (leaf 66524279119897))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel)),⟨(monoC true 2 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel)),⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53762445) (.fork (leaf 4440525) (leaf 138005287166179))) (.fork (leaf 123705863938201) (.fork (leaf 57629541) (leaf 99509896421429)))) (.fork (.fork (leaf 4465183) (.fork (leaf 18144022454287) (leaf 4506057))) (.fork (.fork (leaf 120406926254107) (leaf 464584073995)) (.fork (leaf 125909316690019) (leaf 54843921))))) :=
  ⟨⟨⟨(monoC true 6 3 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel)),⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 737863646672391243276268879882) (.fork (leaf 132506252353737) (leaf 137997098901595))) (.fork (leaf 4571559) (.fork (leaf 58384705) (leaf 141304224768237)))) (.fork (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 633) (leaf 110512261243017))) (.fork (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616)) (.fork (leaf 141303419248833) (leaf 89619258433539))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)) (by decide +kernel)),⟨(endC h 31 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 62129856897071) (leaf 132507057823917))) (.fork (leaf 56515293) (.fork (leaf 1105924) (leaf 1188490447982663666200514658400)))) (.fork (.fork (leaf 4407695) (.fork (leaf 54499815) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 7129) (leaf 105015105872015)) (.fork (leaf 16079760531812474907) (leaf 136904835899561))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 21 6 (by decide)),⟨(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel)),⟨(monoC true 10 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 657) (.fork (leaf 53975463) (leaf 473711993635))) (.fork (leaf 585) (.fork (leaf 138003542139035) (leaf 112705378295877)))) (.fork (.fork (leaf 56924943) (.fork (leaf 4489665) (leaf 49259331630))) (.fork (.fork (leaf 4456849) (leaf 841863304062557166928214392852)) (.fork (leaf 4555257) (leaf 4473257))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 7 5 (by decide)),(incC true 28 56 9 (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 23 9 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4588025) (leaf 4522433))) (.fork (leaf 4489617) (.fork (leaf 39729766433) (leaf 138003676356763)))) (.fork (.fork (leaf 70926889590849) (.fork (leaf 85214231748627) (leaf 16084282273381965851))) (.fork (leaf 128108474212521) (.fork (leaf 56007327) (leaf 136902151184565))))) (.fork (.fork (.fork (leaf 44562194537) (.fork (leaf 68723570810925) (leaf 442166977231))) (.fork (leaf 56628540203047) (.fork (leaf 4522485) (leaf 1030024147065341137164166103072)))) (.fork (.fork (leaf 57842559) (.fork (leaf 130303738880045) (leaf 55597677))) (.fork (.fork (leaf 42548682827) (leaf 53418339)) (.fork (leaf 130306960629837) (leaf 97318524526761)))))) (.fork (.fork (.fork (.fork (leaf 107211444477955) (.fork (leaf 139104396091565) (leaf 86322065858587))) (.fork (leaf 9328181252) (.fork (leaf 792339658304644127970357018656) (leaf 1188499817268455153417691201632)))) (.fork (.fork (leaf 54516201) (.fork (leaf 931005867666333557036501762136) (leaf 138005018271867))) (.fork (.fork (leaf 130303738617901) (leaf 125908377247941)) (.fork (leaf 1198399711211152762293703704676) (leaf 1000319630567095617528907464724))))) (.fork (.fork (.fork (leaf 41206341687) (.fork (leaf 141304358904001) (leaf 56318661))) (.fork (leaf 103915996946589) (.fork (leaf 689) (leaf 787387293610796814962434359326)))) (.fork (.fork (leaf 62127843434513) (.fork (leaf 124806583574659) (leaf 475457037097))) (.fork (.fork (leaf 54225993848) (leaf 135804115935383)) (.fork (leaf 55794309) (leaf 4407735))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43219853397) (.fork (leaf 1183547452574598831010953281630) (leaf 440421933773))) (.fork (leaf 4489677) (.fork (leaf 38118957065) (leaf 99509627953189)))) (.fork (.fork (leaf 4473219) (.fork (leaf 34636831121435) (leaf 4538825))) (.fork (leaf 120409073868827) (.fork (leaf 56728311) (leaf 125909316427875))))) (.fork (.fork (.fork (leaf 54860307) (.fork (leaf 95119231787051) (leaf 123709085524113))) (.fork (leaf 137997098901563) (.fork (leaf 1247920940039696207939779362936) (leaf 139105066770555)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 130307766132963) (leaf 85222285795459))) (.fork (.fork (leaf 452503003883) (leaf 99516876496949)) (.fork (leaf 911196409186092210184163819568) (leaf 467537224469)))))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (.fork (leaf 85218258280467) (leaf 460020114175))) (.fork (leaf 673) (.fork (leaf 69823350956079) (leaf 54139323)))) (.fork (.fork (leaf 140204444672183) (.fork (leaf 4522401) (leaf 4506029))) (.fork (.fork (leaf 69827243663423) (leaf 113812943986823)) (.fork (leaf 455724622579) (leaf 1084509830362490931464203583542))))) (.fork (.fork (.fork (leaf 42817151055) (.fork (leaf 53598585) (leaf 1138971334737397541162416439372))) (.fork (leaf 4506097) (.fork (leaf 470893077275) (leaf 132503030833321)))) (.fork (.fork (leaf 107213323526147) (.fork (leaf 141304358510783) (leaf 4563499))) (.fork (.fork (leaf 54696447) (leaf 132505178579145)) (.fork (leaf 51809779796) (leaf 4588005)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55450203) (.fork (leaf 42145980485) (leaf 114912723574861))) (.fork (leaf 57285435) (.fork (leaf 4407727) (leaf 141304224686273)))) (.fork (.fork (leaf 62125695672337) (.fork (leaf 56367819) (leaf 54352341))) (.fork (leaf 62127843418129) (.fork (leaf 1242968575382764907675556429942) (leaf 476933612333))))) (.fork (.fork (.fork (leaf 140204578889951) (.fork (leaf 96214717030447) (leaf 70927023808577))) (.fork (leaf 128108608430249) (.fork (leaf 106115288719541) (leaf 43756789853)))) (.fork (.fork (leaf 94018647187587) (.fork (leaf 139104664330421) (leaf 123708011454609))) (.fork (.fork (leaf 4571523) (leaf 4538779)) (.fork (leaf 1109271653573455062324326170688) (leaf 48453926946)))))) (.fork (.fork (.fork (.fork (leaf 129207851573347) (.fork (leaf 450892194535) (leaf 137996964618299))) (.fork (leaf 58384741) (.fork (leaf 4571561) (leaf 841863304062557166928214507540)))) (.fork (.fork (leaf 139105067229307) (.fork (leaf 4571585) (leaf 49796268086))) (.fork (.fork (leaf 4506083) (leaf 4538769)) (.fork (leaf 55220799) (leaf 134702591025205))))) (.fork (.fork (.fork (leaf 40132468775) (.fork (leaf 138003407790235) (leaf 112706183635021))) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 70926889525313) (leaf 85216110829595)))) (.fork (.fork (leaf 136905372803241) (.fork (leaf 136901614280873) (leaf 4424109))) (.fork (.fork (leaf 4440533) (leaf 55614063)) (.fork (leaf 42682916941) (leaf 140202833862871))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53565813) (.fork (leaf 4424177) (leaf 57465681))) (.fork (leaf 132503030849709) (.fork (leaf 67626206978075) (leaf 123709622493337)))) (.fork (.fork (leaf 107211712913411) (.fork (leaf 1129066605497276867736515969096) (leaf 130307497500845))) (.fork (.fork (leaf 120407060602907) (leaf 56548065)) (.fork (leaf 792339658304644129070137147440) (leaf 4489697))))) (.fork (.fork (.fork (leaf 54663675) (.fork (leaf 58384665) (leaf 130303739125805))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 51407077454) (leaf 4473237)))) (.fork (.fork (leaf 453979579121) (.fork (leaf 42334217707533) (leaf 623))) (.fork (.fork (leaf 53205321) (leaf 141304224751841)) (.fork (leaf 16516610251866202171) (leaf 106115691372719)))))) (.fork (.fork (.fork (.fork (leaf 42686259806) (.fork (leaf 70927023349823) (leaf 113811198697607))) (.fork (leaf 100617059377319) (.fork (leaf 58203051) (leaf 141304358985951)))) (.fork (.fork (leaf 4522423) (.fork (leaf 55528894341157) (leaf 4587981))) (.fork (.fork (leaf 136905641205941) (leaf 57662313)) (.fork (leaf 575) (leaf 4530727))))) (.fork (.fork (.fork (leaf 140203907735727) (.fork (leaf 4440475) (leaf 464852542219))) (.fork (leaf 99515801968661) (.fork (leaf 48051224604) (leaf 990414902064898750246514917392)))) (.fork (.fork (leaf 137997233119323) (.fork (leaf 1049843277800734667185862017064) (leaf 58384725))) (.fork (.fork (leaf 140204578660475) (leaf 70926889607261)) (.fork (leaf 117111747322053) (leaf 50601672770))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 4972718) (leaf 139103322218653))) (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4571549) (leaf 57105189)))) (.fork (.fork (leaf 66526426865689) (.fork (leaf 141304358969569) (leaf 35737416622125))) (.fork (leaf 85218258542619) (.fork (leaf 68727060930605) (leaf 56187573))))) (.fork (.fork (.fork (leaf 138001260109979) (.fork (leaf 45636067449) (leaf 69823216672815))) (.fork (leaf 443643552467) (.fork (leaf 1143928535577249675705230868558) (leaf 136905775308983)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 58022805) (leaf 693292364427837485998026178580))) (.fork (.fork (leaf 53823291506) (leaf 1005271995260933923337441165334)) (.fork (leaf 641) (leaf 128106594902153)))))) (.fork (.fork (.fork (.fork (leaf 123709890896077) (.fork (leaf 69827109511271) (leaf 4588017))) (.fork (leaf 132503030833297) (.fork (leaf 4522497) (leaf 4432411)))) (.fork (.fork (leaf 4456905) (.fork (leaf 120406926319643) (leaf 464449839883))) (.fork (.fork (leaf 129207986053219) (leaf 448207512287)) (.fork (leaf 123709085556881) (leaf 137997098901619))))) (.fork (.fork (.fork (leaf 4588027) (.fork (leaf 70927023825015) (leaf 52212482138))) (.fork (leaf 110511187435657) (.fork (leaf 121509793800269) (leaf 68727597867061)))) (.fork (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 4506031) (leaf 76425118900227))) (.fork (.fork (leaf 69826572574823) (leaf 16516663028424859803)) (.fork (leaf 138004481728715) (leaf 1188499817268455153417153937504))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595533) (.fork (leaf 931005867408065628105368862776) (leaf 58399683))) (.fork (leaf 140204578824383) (.fork (leaf 132506789388457) (leaf 136901614297269)))) (.fork (.fork (leaf 655) (.fork (leaf 67623924883483) (leaf 112711552868493))) (.fork (leaf 53959077) (.fork (leaf 583) (leaf 88521223397517))))) (.fork (.fork (.fork (leaf 56908557) (.fork (leaf 4424129) (leaf 133605897822307))) (.fork (leaf 55073325) (.fork (leaf 4497955) (leaf 58384761)))) (.fork (.fork (leaf 4555177) (.fork (leaf 140204713140347) (leaf 4555201))) (.fork (.fork (leaf 4506001) (leaf 101716973494325)) (.fork (leaf 593) (leaf 105015105871919)))))) (.fork (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 16079778123998781467) (leaf 101716973658265))) (.fork (leaf 665) (.fork (leaf 35738356211759) (leaf 141302345244833)))) (.fork (.fork (leaf 473846227747) (.fork (leaf 1059748007188411278803332268172) (leaf 52883652708))) (.fork (.fork (leaf 455456154355) (leaf 635)) (.fork (leaf 35737953558581) (leaf 121509793341517))))) (.fork (.fork (.fork (leaf 68727329169461) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295))) (.fork (leaf 106114751783085) (.fork (leaf 123709622493385) (leaf 1129071441495703231432567619656)))) (.fork (.fork (leaf 69826572574767) (.fork (leaf 16516663028425121947) (leaf 132507057627309))) (.fork (.fork (leaf 86322065793051) (leaf 56531679)) (.fork (leaf 792339658304644129070137081888) (leaf 54532587)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1044890913106887354177939357734) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068))) (.fork (leaf 55401045) (.fork (leaf 4522421) (leaf 615)))) (.fork (.fork (leaf 139103053652125) (.fork (leaf 434515632827) (leaf 35736342732817))) (.fork (leaf 114912724033613) (.fork (leaf 141304358772929) (leaf 68726792233005))))) (.fork (.fork (.fork (leaf 16516627844052246619) (.fork (leaf 139100905971885) (leaf 124801482793059))) (.fork (leaf 5014110) (.fork (leaf 54303183) (leaf 4407759)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 58186665) (leaf 105015105904807))) (.fork (.fork (leaf 141304358985975) (leaf 54494462076)) (.fork (leaf 4407703) (leaf 645)))))) (.fork (.fork (.fork (.fork (leaf 53778831) (.fork (leaf 4506061) (leaf 123705863938193))) (.fork (leaf 57645927) (.fork (leaf 68725718556749) (leaf 569)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 464718308107) (leaf 129208120270947))) (.fork (.fork (leaf 54876693) (leaf 137997233119347)) (.fork (leaf 1247920940039705215139034103928) (leaf 128104447402121))))) (.fork (.fork (.fork (leaf 140204578857083) (.fork (leaf 124808194449539) (leaf 134705812644067))) (.fork (leaf 98416693764227) (.fork (leaf 55253571) (leaf 40669405231)))) (.fork (.fork (leaf 139103322218701) (.fork (leaf 35736342749201) (leaf 911196408632676376074215096368))) (.fork (.fork (leaf 4522397) (leaf 57088803)) (.fork (leaf 105015105675311) (leaf 123710025179351))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56171187) (.fork (leaf 138001394393243) (leaf 45501833335))) (.fork (leaf 69823350956063) (.fork (leaf 443509318355) (leaf 58006419)))) (.fork (.fork (leaf 4555181) (.fork (leaf 4440573) (leaf 1084509830362490931464203714614))) (.fork (.fork (leaf 639) (leaf 35737953542169)) (.fork (leaf 1138976170883411369896697167948) (leaf 4530727))))) (.fork (.fork (.fork (leaf 106114751766673) (.fork (leaf 136904298930377) (leaf 955748349207967563039883952259))) (.fork (leaf 46843117578) (.fork (leaf 4588001) (leaf 448073278175)))) (.fork (.fork (leaf 114912724066449) (.fork (leaf 58384685) (leaf 130304007577645))) (.fork (.fork (leaf 4522491) (leaf 51944013910)) (.fork (leaf 454248047345) (leaf 629)))))) (.fork (.fork (.fork (.fork (leaf 110512261111943) (.fork (leaf 436126442177) (leaf 141304224555201))) (.fork (leaf 123709622509769) (.fork (leaf 138004616012003) (leaf 461765157637)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 124802288115811) (leaf 1188499817268446144018875940960))) (.fork (.fork (leaf 114912858317001) (leaf 931005867666333555936184696888)) (.fork (leaf 58383297) (leaf 85214231765019))))) (.fork (.fork (.fork (leaf 55958169) (.fork (leaf 101717107974313) (leaf 653))) (.fork (leaf 67624193450011) (.fork (leaf 4456927) (leaf 111610833232003)))) (.fork (.fork (leaf 53942691) (.fork (leaf 134705544077493) (leaf 4596271))) (.fork (.fork (leaf 4571547) (leaf 56892171)) (.fork (leaf 1109271653573455062324326301760) (leaf 129207851311203)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55056939) (.fork (leaf 4456953) (leaf 1049843277800734667185996464168))) (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 139105067163771) (leaf 95115071070253)))) (.fork (.fork (leaf 4596271) (.fork (leaf 61029942616163) (leaf 4571537))) (.fork (leaf 452368769771) (.fork (leaf 599) (leaf 123709890928845))))) (.fork (.fork (.fork (leaf 18144022437905) (.fork (leaf 911196409186092209084383756336) (leaf 85218258313243))) (.fork (leaf 132506789159081) (.fork (leaf 56138415) (leaf 69823350956087)))) (.fork (.fork (leaf 54122937) (.fork (leaf 473980461859) (leaf 4440493))) (.fork (.fork (leaf 455590388467) (leaf 5218380)) (.fork (leaf 53582199) (leaf 1138976170883411369896696709196)))))) (.fork (.fork (.fork (.fork (leaf 4456945) (.fork (leaf 470758843163) (leaf 106114751766697))) (.fork (leaf 1267728283084220674327277207680) (.fork (leaf 89620063739907) (leaf 1129071441495734758279361364040)))) (.fork (.fork (leaf 139104127393965) (.fork (leaf 463241732871) (leaf 125909315919971))) (.fork (.fork (leaf 46440415236) (leaf 792339655980340863884071403552)) (.fork (leaf 4522465) (leaf 54680061))))) (.fork (.fork (.fork (leaf 4407803) (.fork (leaf 4268551) (leaf 4506085))) (.fork (leaf 55433817) (.fork (leaf 41877512257) (leaf 35736342700049)))) (.fork (.fork (leaf 57269049) (.fork (leaf 141304224751809) (leaf 35737416605713))) (.fork (.fork (leaf 16512106102483017787) (leaf 56351433)) (.fork (leaf 5218911) (leaf 54335955))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506063) (.fork (leaf 96218610196615) (leaf 476799378221))) (.fork (leaf 141304358985919) (.fork (leaf 70927023808625) (leaf 4522391)))) (.fork (.fork (leaf 55827081) (.fork (leaf 43488321625) (leaf 85221614641283))) (.fork (leaf 440690401997) (.fork (leaf 136905641074869) (leaf 472369652513))))) (.fork (.fork (.fork (leaf 68725718491165) (.fork (leaf 38655893521) (leaf 4538755))) (.fork (leaf 132507191861423) (.fork (leaf 1109271653573446052925511303232) (leaf 48185458718)))) (.fork (.fork (leaf 127008828055651) (.fork (leaf 55024167) (leaf 137997233119291))) (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 4571563)) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052)))))) (.fork (.fork (.fork (.fork (leaf 125907840344261) (.fork (leaf 452771472107) (leaf 467805692693))) (.fork (leaf 141304358969537) (.fork (leaf 62129722466349) (leaf 460288582399)))) (.fork (.fork (leaf 138001260044443) (.fork (leaf 681) (leaf 124805778268291))) (.fork (.fork (leaf 475322802985) (leaf 4522493)) (.fork (leaf 55777923) (leaf 53746059))))) (.fork (.fork (.fork (leaf 69827109511255) (.fork (leaf 138005152948451) (leaf 99513654485043))) (.fork (leaf 4440451) (.fork (leaf 4473289) (leaf 102814740209691)))) (.fork (.fork (leaf 56711925) (.fork (leaf 46732801155093) (leaf 47245819920))) (.fork (.fork (leaf 133606032564323) (leaf 132505178579089)) (.fork (leaf 4506023) (leaf 58384695)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768245) (.fork (leaf 1158778375661147563935220793428) (leaf 70927023825007))) (.fork (leaf 66528037642343) (.fork (leaf 42414448713) (leaf 110512261177481)))) (.fork (.fork (leaf 53401953) (.fork (leaf 66528306044981) (leaf 141303956119745))) (.fork (leaf 80823165411331) (.fork (leaf 62129856897103) (leaf 16512158879041675419))))) (.fork (.fork (.fork (leaf 138004481728683) (.fork (leaf 56498907) (leaf 140200551833775))) (.fork (leaf 133) (.fork (leaf 1188499817268455153417690808416) (leaf 54483429)))) (.fork (.fork (leaf 931005867666333557036501631032) (.fork (leaf 4522487) (leaf 478410187567))) (.fork (.fork (leaf 140204578693311) (leaf 70926889590897)) (.fork (leaf 85216110813211) (leaf 16084264681195659291)))))) (.fork (.fork (.fork (.fork (leaf 136904835899593) (.fork (leaf 55990941) (leaf 106115288703145))) (.fork (leaf 44025258081) (.fork (leaf 35738221977645) (leaf 112711552966797)))) (.fork (.fork (leaf 442032743119) (.fork (leaf 57826173) (leaf 18143619719177))) (.fork (.fork (leaf 134702322573365) (leaf 39192829977)) (.fork (leaf 134702322065461) (leaf 91818415939715))))) (.fork (.fork (.fork (leaf 121506840682651) (.fork (leaf 4456897) (leaf 1193447346517305449837751713954))) (.fork (leaf 4424081) (.fork (leaf 451160662759) (leaf 139105066262651)))) (.fork (.fork (leaf 4522489) (.fork (leaf 4456873) (leaf 58384765))) (.fork (.fork (leaf 470624609051) (leaf 97318524526737)) (.fork (leaf 136904298930389) (leaf 89619526868995))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 62129856700463) (leaf 16512158879041937563))) (.fork (leaf 139104127590573) (.fork (leaf 102814874558491) (leaf 463107498759)))) (.fork (.fork (leaf 792339658304644129070137147424) (.fork (leaf 4456929) (leaf 4505999))) (.fork (.fork (leaf 58384657) (leaf 138004481400955)) (.fork (leaf 4440549) (leaf 55417431))))) (.fork (.fork (.fork (leaf 4555189) (.fork (leaf 41743278143) (leaf 57252663))) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 16512123694669062235) (leaf 56335047)))) (.fork (.fork (leaf 5014111) (.fork (leaf 54319569) (leaf 125906229502117))) (.fork (.fork (leaf 476665144109) (leaf 141304358985967)) (.fork (leaf 54628696190) (leaf 55810695)))))) (.fork (.fork (.fork (.fork (leaf 4473271) (.fork (leaf 440556167885) (leaf 4538829))) (.fork (leaf 66528440148023) (.fork (leaf 827006209981051255601953849358) (leaf 139104933028021)))) (.fork (.fork (leaf 123708011454621) (.fork (leaf 472235418401) (leaf 38521659407))) (.fork (.fork (leaf 99513654517813) (leaf 4505987)) (.fork (leaf 1134023806189564056888371396682) (leaf 112705109844037))))) (.fork (.fork (.fork (leaf 140203907735759) (.fork (leaf 4407707) (leaf 133606166782051))) (.fork (leaf 54893079) (.fork (leaf 4243755) (leaf 132506252353681)))) (.fork (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 58384719) (leaf 4506027))) (.fork (.fork (leaf 140204578791547) (leaf 124808731320451)) (.fork (leaf 50467438656) (leaf 452637237995))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134702322327605) (.fork (leaf 4972590) (leaf 123709890863261))) (.fork (leaf 432904823479) (.fork (leaf 911196409186092210184164016176) (leaf 4538781)))) (.fork (.fork (leaf 467671458581) (.fork (leaf 62129722662957) (leaf 460154348287))) (.fork (leaf 138001528610971) (.fork (leaf 679) (leaf 96216999387271))))) (.fork (.fork (.fork (leaf 54155709) (.fork (leaf 1143923699357457876775989264462) (leaf 4571553))) (.fork (leaf 4571565) (.fork (leaf 4465183) (leaf 53689057392)))) (.fork (.fork (leaf 455858856691) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169))) (.fork (.fork (leaf 66524816023605) (leaf 1138976170883411369896697168012)) (.fork (leaf 4555249) (leaf 132504104607917)))))) (.fork (.fork (.fork (.fork (leaf 123709622395033) (.fork (leaf 4407683) (leaf 102814740275227))) (.fork (leaf 56695539) (.fork (leaf 127008962797667) (leaf 54712833)))) (.fork (.fork (leaf 132506252353741) (.fork (leaf 137997233135739) (leaf 4555259))) (.fork (.fork (leaf 53385567) (leaf 141303956250849)) (.fork (leaf 136904298930391) (leaf 1188499817268455151218130681952))))) (.fork (.fork (.fork (leaf 123709085573325) (.fork (leaf 931005867666333557035696324664) (leaf 127004935774343))) (.fork (leaf 478275953455) (.fork (leaf 48934106603545) (leaf 140204578824415)))) (.fork (.fork (leaf 70927023743041) (.fork (leaf 85214097530899) (leaf 132506789388489))) (.fork (.fork (leaf 55974555) (leaf 43891023967)) (.fork (leaf 95118293082253) (leaf 441898509007))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1238016210762704572061983604852) (.fork (leaf 57809787) (leaf 39058595863))) (.fork (leaf 88521223397525) (.fork (leaf 47830836387863) (leaf 1109252612881106658073752371264)))) (.fork (.fork (leaf 881482221023039860632889884708) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168))) (.fork (leaf 451026428647) (.fork (leaf 4473337) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (leaf 58384753) (.fork (leaf 4407723) (leaf 139105067032699))) (.fork (leaf 124807791796355) (.fork (leaf 50064736314) (leaf 85222151577731)))) (.fork (.fork (leaf 55237185) (.fork (leaf 134702859460661) (leaf 52642485))) (.fork (.fork (leaf 35736342749209) (leaf 911196409186092210183895384112)) (.fork (leaf 4440477) (leaf 57072417)))))) (.fork (.fork (.fork (.fork (leaf 85216110796819) (.fork (leaf 136904835670185) (leaf 56154801))) (.fork (leaf 45099130993) (.fork (leaf 35738356146207) (leaf 62127843434573)))) (.fork (.fork (leaf 57990033) (.fork (leaf 4489645) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 61027123585067) (leaf 4522453)) (.fork (leaf 66528037642341) (leaf 53286355050))))) (.fork (.fork (.fork (leaf 55630449) (.fork (leaf 1084509830141125496230477217846) (leaf 66524279136309))) (.fork (leaf 140202833862863) (.fork (leaf 4489713) (leaf 97318390276241)))) (.fork (.fork (leaf 67626072694811) (.fork (leaf 107212249784323) (leaf 46574649350))) (.fork (.fork (leaf 4538849) (leaf 447939044063)) (.fork (leaf 123709085556937) (leaf 4440571)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555237) (.fork (leaf 454113813233) (leaf 625))) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 53221707) (leaf 130306155323469)))) (.fork (.fork (leaf 141304224686305) (.fork (leaf 62126769446957) (leaf 461630923525))) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 140200686117047) (leaf 4260159))))) (.fork (.fork (.fork (leaf 985462537371051437238592258062) (.fork (leaf 58219437) (leaf 105015105904783))) (.fork (leaf 140204578889967) (.fork (leaf 4571575) (leaf 649)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 139104664461493) (leaf 577))) (.fork (.fork (leaf 4563499) (leaf 34636696870927)) (.fork (leaf 4407755) (leaf 70926084202601)))))) (.fork (.fork (.fork (.fork (leaf 4522395) (.fork (leaf 56875785) (leaf 1109271653573455062323789299776))) (.fork (leaf 133606435217507) (.fork (leaf 990414902064898750246649167888) (leaf 55040553)))) (.fork (.fork (leaf 137996964618331) (.fork (leaf 1247920940039705221737177874552) (leaf 1049843277800703140339202981928))) (.fork (.fork (leaf 138005018534011) (leaf 97318389293101)) (.fork (leaf 117110136348821) (leaf 4440501))))) (.fork (.fork (.fork (leaf 121510330736797) (.fork (leaf 53025075) (leaf 35736342732825))) (.fork (leaf 141304358904033) (.fork (leaf 62125695688749) (leaf 86322064891931)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 46173003905) (leaf 443777786579))) (.fork (.fork (leaf 124806046703747) (leaf 58039191)) (.fork (leaf 4555261) (leaf 66524279119897))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53762445) (.fork (leaf 4440525) (leaf 138005287166179))) (.fork (leaf 123705863938201) (.fork (leaf 57629541) (leaf 99509896421429)))) (.fork (.fork (leaf 4465183) (.fork (leaf 18144022454287) (leaf 4506057))) (.fork (.fork (leaf 120406926254107) (leaf 464584073995)) (.fork (leaf 125909316690019) (leaf 54843921))))) (.fork (.fork (.fork (leaf 737863646672391243276268879882) (.fork (leaf 132506252353737) (leaf 137997098901595))) (.fork (leaf 4571559) (.fork (leaf 58384705) (leaf 141304224768237)))) (.fork (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 633) (leaf 110512261243017))) (.fork (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616)) (.fork (leaf 141303419248833) (leaf 89619258433539)))))) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 62129856897071) (leaf 132507057823917))) (.fork (leaf 56515293) (.fork (leaf 1105924) (leaf 1188490447982663666200514658400)))) (.fork (.fork (leaf 4407695) (.fork (leaf 54499815) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 7129) (leaf 105015105872015)) (.fork (leaf 16079760531812474907) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 657) (.fork (leaf 53975463) (leaf 473711993635))) (.fork (leaf 585) (.fork (leaf 138003542139035) (leaf 112705378295877)))) (.fork (.fork (leaf 56924943) (.fork (leaf 4489665) (leaf 49259331630))) (.fork (.fork (leaf 4456849) (leaf 841863304062557166928214392852)) (.fork (leaf 4555257) (leaf 4473257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [185757470720,984185451792022408108281874,14183886583664689,65204968782393498032838927323195,3961659608259595000986059673666,127596536630518583369,8451416384296620163979120717,8451416384296690532723298383,4586521565243456971681755232042199650414,122368679916897112187,8151540208433283004430651516,3822993396831870252159535779965,4001278522268382470115626193022,36775956607,38386765952,38923702401,40534511746,41071448195,43219193988,44830003333,49125494918,51273240711,51810177160,52884050057,53957922954,54494859403,55568732300,56105668749,57179541646,58253414543,59327287440,59864223889,60401160338,62548906131,64696651924,66307461269,66844397718,68992143511,170744811672,118212059720505757849,118608380885760872602,1901354979484,1907260625053,127989809984170758303,15624128417435818,15575371702440107,1038482444534174224814254,8451416384314775299976958142,1761687081152,293746477541051749406670909783456389397697630408,122688147658,1439801270833192475938840372119165069064391943890276562,170726461651,305741993610885359085577106872766697684,150605435093,148996395222,145238757591,93546141322454630607524528180994954336668687929563,146312433884,147384996061,37322139533397152902651340084777185,7962944238798538692620816613,955396255074551249113318,133426352359,114098213096,118260847290719539435,121467608145554378993,281815159004974887521045105129060307206,1344012992422486294958008871585589908982561201649193234,244597424051107799771622916636940865812,252573684006177816238196290913606439189,4480886232084468765333199606135119810838,8153984033592630577723019545,148461097242,145775431963,150606221596,1840079802653,3644632100508856551023087980836,43812342201985809133755960339599656,15324652449206572,1797660381487,1803565961520,133426549042,15320253865824563,1031704150026294503215414,1798198038843,311057201673539447808240220712296157506,148997968198,126769088193474859336,1846523040073,1852427899211,121503641340619854156,1834710438221,306806014093868873628156406454910215135405183315,15223485031092572,1786386157917,14682447462109535,337644682622688423273093138116352282977,121467801659600867682,15421421283807588,148459786602,145776218475,15131114779873644,69235813989854400959545846600046,119089606531404501359,126764729727234609520,38682501290526603175637321275183071092642166,4721985020816235739213540194724495855994,147924619644,70581075010332554258768285503872,1051739546661867618931076,69235813989854400959546115035531,147386044812,3693336544184603022,122688934288,133428318611,5070913132336882697309108834719,127197027064102097312,148458738083,69927305056287634861903425376677,122296565148254540199,572681748346290966598018158214353329,127161046494980149683,1051739115552189626388916,8615850366254026133736362421,68800709502841121739191320940982,68364942519754471736135082152375,126372767029025149368,541466486057549145621905579438117305,545036269375954353880857889208406458,546821161035156958010334044093551035,305740289611161949215212099532488085949,38682441475266792854423040603865357403099591,4692738435204877347167925724912043528653,1051738754028333201691095,8451413137669663191098036701,45110495644783211040979675639321055,15527370857255395,38944454999495923014058473184825829,1041729071504341245628904,121503834854666342890,126764681347112178155,123918058929422537197,124314230557874655726,8451413137669733559842214384,244591987909763624186192053007472300529,121936281575574475250,150607008243,563610084124321720607035296874336757,90989004122520579011160741663113041916900956967414,4736606528769869814110629977566932472318,2482854357921166175034143345517562073190911]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1059022911636903880214354384532375571367151752273667414979856945561615176000834005617460629839509131701217791053718982655265110738012723118532768548624589387190570113090967356876478946408919214235475982909576536351784497594896793757306179383912170809473810644161119059725146668648633421478561744107294976940516885211118008494225637781831196783828598941971383964202497577995122231873873167719144880455667057944818876645056443638800514469495430554855798833529514740757849986857337590171048083940147978572661304043911734482440191692288007506839350896738385759604616860873109181875620869118228340980431966005512058505569186245486440719603987933493608022800851246278563191398209407507694216043565061748660709550606431832305024161062961608622704972237373633146239030771402875845005572764750454287674798373739982324018526318581242409427143045809615879518458277532457154492042871782320559518653168554460062237352855665182030212389539850015247393770343045258984409392344495990296353397319945306040988057096707269236736751603766444908060687027770015730716447462214961628919253624120976228770454138686896850300579883724500844367979215483112755161693627988510928625101681312933226278741062393501607252158922523059877750516883165023126597132122527744363592947788493984288670306971584293911575498320089517393110733847875218681753087789606783805683122274255766236174768139250836013451399638877903078075738031871769941378032990770779790046340101823505256519672763859025305566219712317329569908184258179915918254362759211557027991981953120352035701489448840145216472759213001006205986916298743743609257557937860779298292388619242208762678102722193112055386616885393831444550649547833591230390694797548632165179198977376617885519457082912737530554168981539362985042480271997475922263032024485245054852764494761140951475738281103027356701682451506995064554292453921458976868378863156700567865597299711462050067271467422250527491423734517140004122141906134194751701021709146688577449582729939251066134562417457531160585178430667065332132661765606297371334652950409010525689150463813413429862525730738174974546983732072644809536222022016520896982636967975859097954724825512528233029603814663426744131565143149811015106975625465633218801800506459186872524690828601346369889812070435790506240759578725395518977485333671887184187343000584522792392596268012689344837676773253910947258354488686497600658129192124474639807400330406098300874866820490958799956275615531360491655396224000299924007740203916942664071638601281805548671749381480589111806888602908112511506149145446162603412829421426701072141914449421853032410463593114691639528090180411010362276942059634906342788569383697132926472926571476184426300830599748884281390801275431840226111832057912894815174443444673254819167687759004038354709415093693719213851994301005626653552930159757436100508656076154352070689272515826644835223045296226151019409835219687849438175527675504544093845496757504717469129844961957635393788037389682405064654683737267283844338191784940531438992676530529066359936402705346306336084773785659586781336086211040940396955536049352667413011392520174210353456629806504258118738701413767185353907090435068010463888406068541093258914535520142375891086130055218170463319502173416212576547159107689094046760650473903982910718571885050536790526441628082566998066791616401200177196141335668114013357562486760238676262706762366115121894542707416394850427901280078037493535671051874822215182480799299142470)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [303082807363423605350829432214898610688,69235813985132034476676201386498,20402606598,1870148243975,15122317612913160,70581075010332608579074835452432,123763724817,225985960004830868458990729612585734674,15623750214062613,145237971485,1031694024650072796762658,4736615763168766612058005986942802563621,7988688514827532859311526440,133427139113,14730843690865194,69235815202176403069772645077550,69235818830280045900932190638641,147387617853,36348306535165232635871158169145921,303082401606292808860307489078749958727,297767761025218769955777777254577214026,281815078043705989663732045959830704716,15623756119839309,121900248380509000270,4179563652427549416711757435471,679528484558416112003433817416777509577858674813735509,82949852973047826185738552011429001487106198213207,76006292801014731719675900597689718104484476097114,329669233399475295934678516137870135904,738882773297307725045615522933574619929870211503232406207181460085,334986226591506927531424716490396045945,46710264442,285804709538530755002259443106014761604,148457951877,249914985150582943811691784691282252439,1038482426519775446143647,36347989618887512621907166960292513,1798197318312,314843287451682364179987028236702886542369755827,1785849221812,122296560900822831797,576495316749756603471949587488772807,4646336825053666954309271387596708221640,1845984662238,1038482372476579113145055,1845986104032,1857798705889,8451637449356940001351635685,4480888184989353745416208901944534766310,2308641085631612934034811810755975228691178,301819652241779611036573087169730688308700353273,212692057483966287548131021742082003712,968383087201198362727169,69235813991034974528477326054148,14836409692427013,1047162827177465470486452871157899746184854482593674135963113333102018295788539901126114120496,2504638410930206115896554092240310257161031,4437086614293784211702045217608,249914984625687902164601470992006288202,294727710329787096824906945048943970012180353869,1882544196037971642628065409734719616191515402928147613930179407514819421603468169,64551381168364061853456919532428,25151445798269497118827035401327502,2463369707872201144949461135736944555560247511585679,14183886561088401,128386078372599272339,549169008486515828000829894096393116,547384156441394481003522535983223709,2495521093621986808262248766227399468946193012331429,2519635870637946706412609565967218138770515899290536,15276268031677357,300614905613042174073052745838492982286494045103,68364304203378066814949416604599,68146426756463839886567170741176,67928549309549612958184924877753,14735224557114300,1377623211850386526378156541195948244702147,283144549279841255679351079270186554308,9833197860365142662722582444608522269206364668666198791117,124314375698778887120,15603919850086263618698322605072039568450461308598980709595844448614418325064030196690,2504627775564628150260699779065922270434259,3169205088571114717585278276565,147385455574,4586521565243390470136045589608084083677,20317618562148565466964223804550164036153524618826716137,4338039321449963725856814863338,4337971620718603565688125330411,35988392738107821196961038655267203012727792,3169280043743052467044669723635,148459983860,766340221607808311697215778141785238861639856645051386,123918058931033347068,4912455596463784758257938600957,36306608944863844093568169645055]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1343283878872776576575656410478257494932876950764988629858933809158809519678338025736627667919660284939723309764415428914830591800202665944536614778550449573495558205072118358974147379082389018585293831279908240711126210198333954619213750506699475711785858696551601527005493480699949564241367406915268024603165883254658717940689900072608385095029278607205472289817452563310162057521892141877240265599737429297315411000817727171145565572467166069955982108606879831623571047336296939821181057206119285669051264743148672494637901388847447324065468639335988559654141354448044357282165604582967737998698004410912659879932511463466367514582676206780669513415138842283067547170063456666548597547303629799985870543164534411210639014447037562616367633385062056843230485571771819352269617464796327686997902545040479309755786448840249208804223487430129577927442978288816590096608240785702286100964423693105550076400970347543065341277085358653202738963931851452605402664933352146448383282843085451490937923015189168179910720563556350841419224970951890222809633459447896461734962588514183639563742387248502911887915534551448882876889940439769220206984180089427623615771572261292207207399069378752228646277814850627341634531679920661706457627182431721547171297724367366567891669189635820402920563259792598116157849880722314967535784762811635527145283121661596601442441973648252817861759296272759308938533498363781806115021717997423109115084576866789644386060720558049257040520944898417379635007519559274111558913390223608736841599764769485748163893557347567589214504569250489779920561149629151034113902028689626571562551256254160883526405190640016502151384795296403769386244631276315816758224656504651078088954179696066178959716455033315019988845487494246221554164458669042520834693013459871987741136787714676293040505274706410057298823515778152480292969935652552456418368443005017796243195054035520545488970686906714520704315296637146426317975933979628095189500626234305965275416874176629063016816408307913984025588553088617437881380662100555850405719581148979696625111749170520676644069437641340445496645931268712041228373908218351603744946879114224166039524276663698962995973190510797192237344824693725502890614625709676579701116831248236797957504716992364907162246444241375970908430636104936434162041068859453934123483112590929727945419327137773762401745393799789272108796402363344396682205397038284606999932489049138308439305041143316179169097753185465912521854306120143232169919501390440943441955444717774056109456773347967447719973044574789154687978346057856705325319070411828012783390832558487886313352605664147091567685148300380042682275261255044287129422528950662477406464484181302240308259721158819814374117272589916140299049049403309103207782716569482724633471261326263114778496631605288583853158705687602101633147413747970675715754758951751202503252260010290536758056589570159850720813353155267993662972790417568650745657303037846498902811751685929238232095064542553488128795100947670987272656029069454204218086233165973892183693271217725777169734677331630395351403166156522109716663579613350748648745021844469772637751329916898828181727451013449640858769433595022141079590312629475759150163540697732440851723054768598130998641324)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [303472702211391326654403586,303467979844908465599124487,8451637449356935600889205768,38682441475266792854423040459743572257477641,29857420400348812579478538015904778,30506536735829361033118351235912715,40891873363221060489675868710016014,29857420399141067405525622757692431,36348603640773775629367404450026512,36997413008230420575052420924675090,38433018487753313394195782588405443281425427,25962752096817538778953089885312020,36348613544294089912409603643020309,25962742118342495460176383590798358,4516285764802221305012859180055,3307908780684086572792720856089,2693854246634682870958395888666,3644650234838908665829292250140,3644650234838872628229737813021,3644650234838908665822849799198,3723878398533908756916214699040,3723869935610413541557664486433,2773092081736095763897082582050,4991683760158784831759117456419,4991683760158820886948710454308,3723878398533908756920509666341,4516285765982939033117445461030,4516266421989107470946063881255,4516285765982812925730270483496,4753961791930654664802058638377,4753999269073784576075503768618,4753999269073820604872522732587,4753999269073820613670763238444,4991675297235325671585865274413,3723878398533872701730916668463,4338039320564501984921908876336,4120096588261364548656664417329,4338039321449963725856814339122,3961659608259595000986596676659,4575694797429831507103957062709,4575714142308998702820923479094,4753999269073820613668615754807,4753999269073820613670764811320,4912455596463820795857493038137,4912455596463820795851050587194,27585315112239720600590357585597499,4753961791930654664802059719740,11107018054345552226680508951688139331301643328,82950254462697279297294167165133973337140950111297,10125714474249002219938788087332641783094023234,69235813991034974528477325005893,1762224018506,1774036620363,1810011362380,1810548298829,1834173502542,1894310384719,5486784809631421341623958738000,44785719597174923942692205560665169,44947978874004137306083783570953298,44461379309302662587322272380752979,44785977091124784314196519618745428,44786076203709068153779755927016533,45435113311025921607346067968169046,578212002633638396551788109022762071,38803245693227757678421519636638503999542360,5397653126802873961831221793882,44217812128272677170821682524656732,44217990394058842542234905365320798,44218069622222537542325996582736992,44218168734806821381909232891008098,145236923491,145238627428,43893293574614250444038526504080486,150606681191,150605960296,150606156905,5556109451831402637018309694571,45515886342906384077954306606961773,45516064608692549449367529447625839,5437267208060006130627993769073,148459918450,148457886835,148458673268,148458935413,5476881289317138299424765744247,44867027501375695995801217406473337,44867086978116139380684467528078459,148998231164,45029286778204909359192795416761470,45029366006368604359283886634177663,45029465118952888198867122942448769,36723439874639479528639016658143501472502914,126332283006326477955,69235813992955435547764557419654,124314472455802131591,4571900057289818050750904058032910177417,127989809983096886410,8615846824533484254498002059,118693294010553799820,119053577582696928398,123125280256248845456,1363491687994655660569698359465573878940638447817857241853301907,168599646071640627519988157730390065953971755997251940488341,4542657041382540230140463385673344685207,4542657041382547483695381073448393118873,124710789224084608156,125539504332078912670,125539552713275217056,37572784662555618309919667941095155195253923,127989761602974454948,118296880485785015462,119053577583770801320,119089610778836276394,120710959421247788203,7991968198422224904444122286,4450269448009926083992210289767984796848,120674974607915553970,120711007802981029044,36483881088327079429238915236258341493478582,300704261058283446787747518862065660389543253176,2447661063330048514261707173615736147557169653028028,3049092192575986951805936803254530428998846,2967424424514961720574726897470906058249409,3010980567480841843898038847222172389315780,3021869603222311874728866834659988972082375,2308641085631612934034369088898206199452872,961889436930902973355212,364890286119029095918406233184148296911,304413576891686011279253352534727824594,281815159004980933183323050765439997139,281815159004980933183323050757386933460,2308629782568803804637782431802339120911573,281811264752620426047860531181550572758,32291636424574613711617968346076376,36348613544294975410179332346221786,36348613544294975356125141701498076,36348613544294975410179333151954142,34238985495089327422093531833013471,25962128096456232452716146101064929,25962752021863695240988312292725987,25962752021863695186934120842269925,25962752021862809743218582783792359,25962752021863695240988311486993641,25800473008111698387069222691640555,38782482959815115313539482408293613,40729594281769365617581106337092847,32940752740710725539804434764240113,281815078043705991434781679190300431603,4912454387537766925862673224949,3723878398533656487157964772598,3005520094411442905564027346306787143685368,3016409130152912936394855333744603726451962,3005541367739193020033206469144709516924156,3005544026357473576047363135114132470994174,2967408469316297797656129390274429104002307,2967432401262328468139465179081774431311110,2836708798854573780420862062750483572135177,3054520755248058044302753289776961766135052,3010985219048204716938492022647257755358479,3021877579969678622293605116270857345144082,212681753306747125441132805437084669205,64571126554218657544724111562010,9278111914186125189591546844328878103845934363,175756991068504940342545984981607121294364928513309,6277775275733387951605949695092331403087179853724161774879,2415140153840281348649304045378882678240077372560675,281811994919366157507995793282596869412,20051239430799757416204888411774199292816597413523461416,161562561265186265542407556048097719826171958637806303155502,87876359228822973338559290498475809830611243099519302762943025296545082,8533844406189608695457748287,576495772311708179106422151288788288,1051738321682768973370703,8424816769656296485252339025,2554350861391875654152300898329884454942299536790872,64551342482737834185323328935257,8151553195445514046972728667,69909257002875334939249959605597,8615847119681389467405227358,291121621600943313329662244648699139425,559878120757249813249029002637710692,29856974733472189069246165476152678,317876058045839865010221306329915910777189340519,20449317397691727790729394252195893731620760012139369832,20712692780744147975120977248483694559225992342017250667,68998129505411795858253979915649,547040583466300097239977017287218568,117417871476646876553,7965365632212632336587396493,4391782442639730035315768994933244040592,1051739150345117590459794,7965365337064727123680171411,65252272841234244872065558091157,65252272845513925525963193030038,8534839054684247048303482266,65252272841234244674155075638684,7989543853456819596862985630,1051739150345100408493472,7991961705168306560635377057,8151539913357442009743168932,24264446815160318049092466676301646862530909608,4691407260097770480734517097130224358833,70580908382810644895949970019764,4722649634814009722271933780220228703670,40242836246231324307301269732038071,4586521565253371361702783968074458273212,38944752140164938215969236926338494,38944752140167004341403877785998784,164259753417111880487732689999586712580369539024736871880130,212686864563100137711684613937781183939,4586521565401924166417029601062353180100,297767842768886324823196557418796848581,281816538684202956582497904739791148486,4631715641856393127184630365823930832328,38944762012252738395126713922524618,3010980567156293577258751758876491555902924,2308629782568823617723482925987616550819277,8424816769656296485252339150,69451851452853045027949425825232,1038482426519775445095891,112692685562221422453917425194896618833640752834509375247128024,1390007563369841735866540662214295401723370691500011600625112540,52808830472047133735746673672910593901714058243820555007635088284706723762784015841,93319692922339490690746725823019568450163023168758035271220286749513186,36997254528934768401990164135843299,4482691348861447499631096559309519951344,6324985407727595676944097600234329251407571223924890589187408617584981966951921,367549959491002583521650454830818366962,2415140153840281348648739536257307215911601737668083,178011068425796203676244741981298359967300681878568683539546336211360717810565623171287479146946247066749901750019446512955189399232470826311854691839]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 52947521203714540048032168302680764344534602575757066230651437723953068046039725083804782333578992678585041312257449077982237512692170460207349055284496698832895169078333575145257994149836493439810625755448915172123635650565478619059611685505059968245771256816031128653280593830421775567027167758841179011986982771666057367875272537748767977874474561740566236445431160532851314009251374713761742829533335457792551859155543405336030536161469827236488957675114769812160742410950947363900652739821170574843903495683243915640810394863906082033737805585486340578036132111802203685322327667385704897472705305249905556594917770241497182734715875976125396636365450678797667141889730600406655044659139270129857095545395757315235361991353638901111037191751678601722912793327399626195523930435060512713701825078028462971271446105461108056733730108910478991273854707945845622770421804969338669180285668276634286722272596333888336438820064329511466059188273645353456170658721202615248537588574528286540653852931703725963891305640236077669787023592778243375189853412126497209867204323855390385095978987642714584370907322157730980525454304766385914971844828716360946426999878353619403198900578131112535137159171253778278561133289818335501986261681617668015932594423744160258887899736727807722300651691797990000966081480362660651637234021304439245526576446902896846942911030438555022254093524584392389916495970986790809085510118371558755505117399083521790735042850330639921467230036956152423593182863985530689142152381150384493574541216611933799864234760632351090998392077200802089276148595900207236478458642674596084292706630088423099091828288114692041674309307488629671472807836983439873046781085525511150972251398252196473352900243189277032607198151930778328575242603586197415677739736640137732123073708184498399436818063269825128664849497206430747431623561470906275448152126512398190535274089843989427269248466567104123680040405464947715727881646101720062675672920300607221137281529519313058305491210537189525695254457463050788293785604666510434768286203444044859181604820985287283342619011030143948197041390875646764624199675452028947431166627051452550695564362428200698142867587076083244133625320894768976002480253264035854687151148118200607302451181224860501724080020115153024133802230782849883863455229928881297952798740271969771615373720626556534836357036484929860121451606554612383211736130688390396617767048483238212528981087079111314610150201868538394143380632997699318200197363094768742030997287711445519916337426580390895889208230800451361057510033449854101130062048144209275276198472025483344475150073735517838370562721196600791232467988511248970649550769351947749909731076488217341309375230496660786887116284924679324890268444309407602618077763935265446821519089372452425942871949987095919002494834075369292105851622586056482464973926618327713524819319775759689183916488440319750912519097971416999799026195219265346387004577825368117003986938563920781607159781397880131891347192043049829396537196863767497278612674893978416339423682257472279085050683468828682707270549408115326677223066666841499059092365783553456282386153058957487196888280411171577556333990216414224085153981552162852977306430125074136485748002457794208609525557084518895590738168586311528385277597341582030167062688011567346729672095212069258479196767862895617495325268989780386156606382303990312013068604124409437826890830756294096645305110308379638698756068709071286385118231432442196164513475283519616085967909079826148617914020480427481794855963458063519533142282604408451786075629453338615766107265537670361323948298453816578543128190742059542774302221014316835014967458119446032473165460439213733462859308812002180795826878463103289183010320051194718467849850381819843334076645248584187611973502)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [4333299087964581890869832687090734831106,2448391814148713963530308778837713883280686157764151,2504638410930206119524807686988434405168699,1041729107541934894618194,1048517509358860717889107,69909257002875335211928843458133,4393631044447306821712476560126812984919,2415140153840282015210809400599950812530511355942499,576495772315336434556851234006439524,8507248038050211569595913831,65252272841234244872074148288105,38803245693227757678421519348375142498997866,8507248038050141200851736172,38803245693227757678420338756772017273738861,38803245693227757678420338630653635521320558,4912454387537766925862133175919,432660397084539586034087986762155694796488456410577160065815894116763518585047439480448,29856974723800044138110248872810113,4646863663891627600460940204167673255583,37403100767231881279788628933220053,69909257002873137187027163322070,1323520501884420503410255345146315741292147040444511627212068568,8369173125208409307160057567,21268923138627950267276329494016416511377334763762226919,69840116355162356179978290197510904252216272280640278199363181600766373210482343322218572596997271048035139280913150613251,38394859732333628042467803978976068667580187220661359847198913019922622378456409290528664279650929993225186491807926765779781272311597,2415140153840281348648739536257307215911601737668419,4646878104967265400450282054610588899156,420225425039071097194449215748726835431400913447407646200204064076875967683576188737374,8369173124109462812522026895,329669314529093158654852810641228863377,25962752021862366913267822138005395,4677450348870318467740678905837886707611,20721069747036185172960396389223105014427036432510588836,764474927069399878960349389390701086275497817366304875838046248926206597030,309093609858368445985906953088570250145824752302269499121544937159440406615765815189577962952513137666888977036187560,4697647407376458164510229764724022142104792347511911248358220120487926222805898759932415317641324300142221235,36348613544293647100473243922864052,15603919842849258041366060391098853005407467067769606667993309196148319324569459595190,15603919830184277020749013202230339275805098037844148854134631242123026496647948507064,2447293189861561212849220602577065442344032253614013,721433390388509215389261233564407209426924819348035521,21268923138627950267276329494024885042862877121948161986,4722649634814009722272059883210698725316,51310292678484844789705595665077717709918445495830243841891512062642677075438770130,21268923138627950267275761576643993950322415440973567956,314531178920529835935627359749734557078174044341977125712562426801294022587741050442799171706866293097609478557176338633232593878526302189,3533908851531107772193948369274135243086297829014354808984818691592355779376969304851617787,88065599320100354073328947948655607023502211979260,4722653366836945422578283156801408538622,36348613544294089912407404619765759]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 62309704047208354405530036259748582381865154907898275197422379044794993182188588024834271566286640245368865355277620240310144216041687095806311420713967445841331447294826691664279135457040349260850569817269948914665719087805740526569604337227615379493864774892281936292227827799772118468591893156030383332961034001648216984673779458912172264903281571745954854183405326608327893832411011986279322558321097651781720719689514666887446344605970552367943409246274950287852563682510103248792636966882011457135037772127883447487100997476302388305274540076323323280524826866563150836448153106211432835527326799340821000007277668437104787142501861529857803892889710743235508459647967902022021807701530620320638923737170333472565369881249721057578240769000470658075502372156837230589282515753645509913288457725719972164588132951357671628933898313704647214224435585010507568430183496662384448617318649516101686130633673952578691180484379995185240416213262050706145749993681561000922355516223086549032804505262863418130745123448990031534830970542579379276243100011412381295177945518569758019946595211487469994129257980913847842580952854642563915773920845983796785042676067954831059256525499280707405733002027968217669779765725077539274616268588870358655459103253943791714590657554227798895190834366389709487215609590596080384255986703593705914650874370206607680860117083431477916955014015552510910071481602100920450329196246917409837274084264475632693480672682727064108088956355095947066033687370862286566652806492371538654836383747075657362337186517961500529877364877873773353755688285205613923127270218765054902372252394338807029145560587334178297519713366191445066620994264529269518004475483714377037821668531274731118809841017049092518608561480010604388870004910244016258352063609519055203967238772795004658819059048625082644145713739374509308945615784908083262773038107774629526031595641081365031764517047953894865767547609398506781219140073965389750792718546973216155207081961528518627492256262847827087240406580207414950827291737432349339328078907232902348013213810929761187565775662873849852420811742898351824921672770965375666059614492606647255827727766075297304977781025088909461381967555098020576258928345436969334177649603335848030000039502810717307133254008423738745961405736892676717580096451093352698917628400512701400448130118451754011937167973558217046575231594953690233340266692503368825844993017403818933558943363906755095434605871463594554456657653608630832313605765973928354997878294971865693849288746370336663256576983274426001651474473648724992529059195473580452838917589820968805579524259214188155862912182408783530519690878154646846692976321607348589801109962958282602262766070712926502647437614755446374201963776050360234753675474810685028527693854754872651172566279470345463597441721010299380132536442923629754254797900189411573454183991937120770728987639148244863852586623764156567270649250243574892106654374873447177833588721258520235464350847969041999925555593834576147978645536351534624281779428150861)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [570911811031784087508575155484432395,38390554510805857813008153553688710002954114703582447741403159224719604916112354646873211147469685376528105936308784243275520219912417,10125763474909838835077526813420238141982349539,6277775275733387951613925712262623883757730664175192905956,315253780981579327763806635892103379899965408932395298988795988745952331859753258888245554898781936527594744616950004,317876188716927786628867845950215517285981264117,38803245692984348953718776250015560152553720,169752217435575359644756892615878868601145606380972607445259,85178064450114499509838274710183618680644041524826530355878211,4722653366836945422578571457546304428357,799216189636168608481287340348420306209101296699262067084694547232019520756972756027733665741686980852057860527448349118340179319950889240313337778028141879324940651,169926009055267285430760043573045173206958924205810600925669736547546974839169992354585112860467675346510968497765286109358692726,21105432402497107440162884625187996019785960627181892444343815159282971796815465148167539476403509657491841160397824260008442889060921967594543581,53800544923583996900971076908220796074595853774889807741602846797373612735031860651884139004629641488569979266403704772110366603477172767706714005746372475673806697016695295]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 315456533786640519038480603947911852339440720362773540575850678089000163265944170786603299990152493789906104977616424378133959573118909178500777394382933505559239434996629069837871864909217243922430657938574053803119782733455752352549448762989275580930677701797592447600858693018806336060361105843225130783175660093228940865732154509466233078448846598186106845702215118023082806591185515390981738935690336839668432887796916945657359199433041072439682741168298280716104554641531376815856406540990482545623740376448750533653024302446905027874858833709246547079904025401425549987996875675941365616864325593491446992911439313574487645259005067745687106228772946076693812103938363339178200714724117099426909931491550622471006445828318653885109946788258347407714584145957660172000105930698822461375526095648602485445127672339857116816016540732513533317864104632885213482458119088389629120461701585073483518965933809837520757800439766074313318696643768061863997371241116969327166337936861259016662555566970478530609393612476486832512912007679122944214197181295661591698105278690609044458812086413007058418413363361370725309412828836689011738550832466375912616805487006008541217776943805483571520943416303083525362732121625139605154139872819681824715223266728996042772782664457978441397673306926258895072326575555283057976470312789787960290459515859848716136745445981555198114491432128472321456563541760452659016701302277989749284899306439405776140633708396598784524882928350605244068048987576585200947494888530280837077470666594576879123008763586756055838679915082454538292358423949381009824185866743920631919778164841716354667713845028493066817802858309807325892304626856941607305861162129939802064451364069496857865152695290631335326475675946568219795710155190525503568126064721434844573882311422704418965103452495752789602970901208886871194192814618628610435281372056425823276883260330001516664534432884898073054290475929867794585774774671575942048575520273300846773549716971350584867265276627008856641779828725138604909049543557257068032850402123174747710101832439151320643782876027060713846536924795081013939357143364581242726585671298771568492630778274357512559991853315094920775785088122590810325439428750094940967459364100535748097536640138865623760817211272048151001837625465425915006019638316058142136221627357235258486992801984201958940959648388367219356507901646106250118782792448929223569641476867910484124154948889352840144710929876190635077060599082506696908337921599127805991717266319268382621905000406384595336278412617014329812471979905982000175475675861146712783637992987927205794900502119441826781336335226360523435856474682793196140025727308988377150829773007794235535923145485541577617303990674603696582279165265937987692506433796430705785491133945716899372192625385891893321141347931148374)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [766340221607808317678741907752102808027208518245128753,570911811031784087796875900380322354,20721706229928632765812130540173531618869769052817365564,38803245692984348953718776105847593370556991,570911811031785120832558426624694848,2513356830341779156663386094637692055063538621585987,122767824984567291989191246328514787207481524964088100641278210797606933298984240669123493310385723981,15603919842849257636963569374724613673317930824110031862426177386308464948288608639567,570911811031785120832488057880517202,570911811031784087796805531636144727,10125714474249002219938789415768442064013990488,69699441624735570963333232794203,5546280896577899459006290205278,2571157996416705850811686707949459252914671842663008,4736718648513749867438674265843366763106,2532094851959754309516549759701567489012448908420995687001815423001337345729727091806921346754179497442333127475963468403,69691377136631531492494957648500,93308788478035688450790806127877797507416497667519973280950371412449912,164259753417111612857012236149168952490094292346775402027641,175401517386083552689561918865833988542398756395643,2504646386298061983148020118602669902371456,111085747517962432178375463102555456231118549840726582411827842,2532094851959754309516549759701567489012448920182013402863614701603177721236203040562875934603726070714036746245357279880,4391781955594356991497719325428530911884,311810386104683416773501146569926064852002970259,4753999269073820604871717427861,25962128087993308903481781278218902,547040583465091171420362388112513691,40242836246226749388602029670439583,5787361725185962923444386732569228795352118230907041454752,3021869602897763608088399082635996689439397,32453885830527166342785341260569254,66777468166502003115732924734121,362231911494812392124038972763471190700,281812643986190080376190481306280532660,93181479624086525072266518985502425282892467149494,2314082280026759870725047651201911092255419,281812644075321763204737861099017476805,44461270376625900805450058683554502,7991961705168310958681955016,24665860228734599432385841065344579470684855008,28272963882774789978893317655406653478521814471431749179890995597744642791,2967430405310508553880243159746167185709803,86238410063006605020699875495496520459366093429488,69909260629505039908664060517108,5387824571549370783819202304757,1031694024579704052587256,70580937397031036222988394535674,8533844848983805534307719932,1427333270139088012409233251116060234999889925875507173237627648,111085526832618237363735417769863255645050247288905900257188614,2579199288339713026758921670122583612676315926240018,3169205088866370713557492833046,40242836246231324739686424162867998,2967430406040942752696154964602677319801631,13757311338027131986204800709333045023496250498891038497569,300738980751404878076663904919486010218451704613,2463369306447898535656774557263187660451923821173557,25962752021862662169265993644677956,6261846796260341797891015297524080474032497780054759115560185387670279167253317,22167975308038703154684886899634257970746989382,2414407975773923857791826499897623221525547006925640,5517606598340709382423324891613485657693107078618734762826,65252272841234244674155075902283,38433064346607223384994553680562180223671118,4736724327786591513478630894235364531023,4736601011954457620413246537179756075856,554506273035526762797588609878530898,18912126404731985309052332577405966712415984468,6323361343667615016068510425922639121034888181542726200394312588198719210494806,6364974125737275523798856248660136337919657082281940778095992657451562991459160,117417871476646878048,68344497156847119125100475816804,298875953875572919665534340808295764047052774255,727613090710916399471084909006790779224013267125506277731926657572819540852,27720473590398718814375408834622370603989104630609212833792433308513180536,774324109985994935184443336682681687486202372649155453937266621519493176196,1392033866180779867915697979728160677115635072128584462185603232589372840045721728337744777104782789799462338707888497424441047882646,8507020478871200896903879576,36348613619248818948144110744542105,29856945022911246220119567628671899,36348544258338844324355649970379677,3644650234838350151290476469150,4736722380605930410362078749169836006304,6446390438482355621961264585032730701403210751878248332894711751679474432842662,48990582713594545582213945547129894381760714594949055867222750185197587311766903722,1048517509090578806643627,29856964829951874786206165306416046,8377999082746599937883367930588273848456074951366592512326872995582321229854184119692766432304064,281815158975264327168581900466495167425,8533844848983537252933606338,38803245692984348953718776574292325509274566,249909548930010604531152761171725687752,297767842471780715394705291442469247945,567164734880621997902429308996131790,1860289495727353456247540686125900989048195636184328863237012600956585867963636688,766338759793916995195297696270913834044454679795047377,11107018054345552216776988637405097132108651474,2579199288339713026758921670122583612669715366321107,1061138088128205529790159011713027395548297113008996113088586112143177384322358874792171070613091770840606960622558,4736724327756878534389499069343697640415,5979603578744424709159994051716457572869716126194884809110648366147574628981728,309096916643065769215524606367566647357478088471474959583436722770599265463732620288870194680309882966248356841626605,18457285687219904932161597474723493435735579078237466502850407668046970621091984232853784802466805,1034082877503013315147881587370165532494568319441149673259721848793110050398282673857308673235342253334381363567611,15962729410069672001478143749593805345933967957155036111174519553287512323765117927714431119993256907217919]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 5694911462981826024753014700561730545207077142043305544717168192312749631810095036234123944531428539980878388114845527871364954112216850661419033721286303756594067416543083792739753798829658130364183460756565996006971869770519061827915823828668856498807405361477014715945422136911198828472235376267151761246323454570787687659222163401403627546002534644165707664245478101516663274132336355226634352831929467652958375494930365870019802509482398453370630733692059195480747764755936298098661887362148504593139671099169455938350740441008635330226408602807155412556137556807562503988666297476088781310453168235578159994193522863362287682036103216931980173245957493797924383997219618319708809617479511105013569439940500172725105194230831182497458960662034566924948697564156889872460672249349255439599352914519243081495774618996335489477423839233581247032694238014472991170747373172015733028125791279623172205644538821300297075111064117048790456092555412067899118857232673473686364904656981510097614531322055074576159122528508712410201931554596502028007680509021830547308661695934820805689320827008878318775872399694050644610106442785133232358412597773778547394525881694881976385673332245463817097613141844319528879535180689898692841226406226963310931724276407962676674470866066553127563077340407539392332604494770970480436187498709071883748423530274489132209728343897952070579773139235597962933426569647346918358129180293018932584269484827039911836045714771393288908664776605760588228186982649398245224027983953794029027418993963539958997464621884144742059905105135273892631562123485719362653841793214652951446659338897985034701010009808760058403889440767550874443018385407176286496127228093855406669152584595559596724983998805287069372513393991205625129227259200906232391515024639813598328125810037490020222095952517278793436725482734320150162906831269944841100951174121991703602017467331692855572334619595247703271849612333201912077826440135841464687191673844212341211908082494397481558138589526437199497033540360947597050214288872961092195690516423284172523460280243494784116106539512227269774315776524527649869722920062553408873050632615904863156603129032498211246100764665621732208704886494675872460187331349327934141813740182934752608900342226968745138904475223195238750107432729847007104700015195023045683332800114581569551090366030209690827762015777273932757606035615472136472816669888802593042280669368273340874943031060685714426292581494429690971755389768388874815673738092571278211566149791966933165956681008820252289369556822796955103855276677665707479994148150473913435849398585079862856113810974371630634586904807974766878376474693761739921490218346842459868202631535311710911641307053856307457294802632550714860366558577043769710988167748024798043918035493524517806467525203520352546571880224504091924181154937151124837455242004196771312267360713586843251161250630886792133701460373880265475954105175387316993677570171474626853290812545368596104394458989040285358237021465551897319840935202021873723283388518617410818020330794347961278018922649743987598560607283257782622404751155306430463921487063636254479688113412460691913793747486685274550841144101621013038188353646251153247741144380451473947875748390505201065808761389824962918019737602226336700486129746670594233248314161968032295555358650172580627895217615855977278228007889)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [40242836246230734317731287641005241,367550365178822037176870511019734179120,20742921027254307303559575631475240869990042344051566673362799446911793609369882477565924908845831456592937482973627801509184,546200026307794864638329539811836773225708381748145778429628068910900786382268766680513444392530311396086024918510660892073284,572763808951891156921604470799703367,1037271317131926766569823410721308063874797157206506213298975433352111025674401033792574974091961806394506566802760,8524180129313305570764841646823877089846899053569896098992628058145576344509225768205100153037721943495956919203503433,52304903301343184135639702465373843129061606626236064544767577849364481425795030346,19787841759713367429142537507687301877727814402129370443,8580824120582029775240330805210030203113375227819585301757125136313111843028815584497577321020780528734344303991692620,45036969968687645557908744448835163274910666564217480820323959109478032796775238256273315447428529467073518990099697958493517,45780657933576675231729649170372030694717621832552297192019189004161739311916088520326653309173209162527059103627849236585806,368943106131682348102526690450667842119745309046156036842802207731296242682728996279123166045978985294010241380605113467932876111,379096925812300566582428109582051205291509604976487396371014413226711115636118738550998072318333012069269242397309472251486248272,373681555315970850059814019378646744933235313813644004622634570295823183394310876005998122306410864455797775188400480900257783121,5938895422371830357825208014894501080680628562167369541656222525513984326606162,44706441984292521258432786794818777754996464222735340210681634711840829901157082583360720842208671824649723384087186279341395,45615393941379113081991670343363837934760520661811226887198026805343137864107010683870356006563280341315161300621593397009748,46359081906268142755812575064900705354567475930146043258893256700026844379247860947923693868307960036768701414149744675102037,6446390438482255245580077722627891051818805034780882681032489961945964530998614,52141868039476187049386016477283697636460519007896948041648152843174629136134151511,69610099752657686901765395611008777626702269940716871138116990133827734349937909354604655473907570735175028987584470687064,48310539389355375413627436645814472633341177651247587078692951329309254359044955481,5899091891696502915849811246569285239934862818515962006908608617949710057053530,70980021319674951453303596675096758772858616704399970885508485501562994162541871741660437363175646591026979660130221661531,395759938677599235388435961002512159812330927319003617674196705375912464932418720210268,1263266402031103662960436144675781769174366,1392033866180860566918927613527171641756330377780302005398019969078173583025599492406707813989729811000821781082924382524667544575329,317584487130777916488997420095341933856041818109863715493427388450563891647006961962855349859968623182394068187392894688936978889530514840,38771942133812746822156955311860025492765951383372427764508231467373374814134542649130700704945780689998609209566496206186115022036378,21315134013252753312754399870830846996277088755077038516051921979361987160815815811596283094443981793111035933662182233329187384356176840280350109,21315217000790938487966735230425936417082803116433036351278772678786968809487175446917576785633388087779897399283849150376319123602852388987313569,307072357441423585512915204168990432675,310396790137506428492275872573870283774685518326571569588978183877637164857079258266626043358687366065591940176751997502392726682123476393,20151226058685878381467907965121774827665569101691508897900647786409595608341560791021687479997545041599659054504998237025665375908100370396716470,173312764309685861475587490885796408036822250442551780375679422636906642832627875515735316788296940119669299872469185467858918840,3484340366994269145075905971448792558768973146343927454412988150232241447081125222373463523839755074192150393241356732135816003529910534900737288582653374304347841170144679358995901,96626880369158743811719774602828706980206369482261280121872472905543902317830795015182545831804517412349122068192728671392620058332035164203533666977700642921983]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 20573857021511246529574754569458100857378391190248593760640935999645746535268078152229576874733782658525541020675555837958501090174377870696058083624271869606806683560943026175993617005488563116341542834605310321758754928488860291049103258829805259345516120436270914818384900873833139567271073860453825157939428184344791820896578547101908409814330736937707773066621041952380308863616926281968537502060753400399361276193008965680635582538964768043307573498369117136019636968093350542561912531414292966750803060215591407457026401040537243982237305626777541850521388200654945198881214511661144431880026445888573949359947094418699203771915717378605739159552838404047553286220824751323907638963914569633834362741642221135237278559731393748863113549361074302217496047302160752704734093396737642377826395243276654520449219975701681478998089335326767110088854314720998496743138992248466544778356532352922696638176134221096224181559854271437006793990127856016989153295869565718625910633409467145563989450818641787902183399089618612468219808260851921156342187313475066556637461046194270806838152021800149013274432715984096225060441601698512885387440782294318978548439273819950706162854916552509652769097041985810326771336376364816325890871697928168360857233190332590799039810690968753043532826356369141303233061913965016915290498641364078230903723130878981907000116097575444374837866071962276812083185610078184730716507140869907812888399437192026457216750866383274364136406456485376521565007555074755820596472114000825622669371409696591669280585936002123147080676705431685800877081694233441631787822723613165883907197774825795798711709365842554033090248585382776550436042808882221088970941774150574836407816858794844773682270019716667781739524629643703494515584340440666579162695783783129140263060882291729779323683410251581429634603136923937507913871300907772633636990222978609541914915237047479426323133773861100909717189102264827713681384509985882332533705339623571590004637318619242808792524200616901561145840924442378606530884028726714735641187725675584012109454811031704195350724885875027159428378107789270246600246878642101137101696645073915407324236606845902501260812486609419550235058992886202548786906821317278491707229914570167895735987901013675855190858314622472065910373491159129642657980956997850190193092209671118299542936915670438351183429130457701229078453931960237132115336158007448515491276975842699881891784456274080096248325500157641591699856364044817482679506034418007270372513784984482176167790690119315975333213497422390755631133425936943844267863346815047653455691479938174565812260634552087881088132068891239972813157330024205166199018251055805098580662449835175112125321276370569779376344218371821226566734325947522615216693417380055663811461673521597112887712218833937342288187661049579629283967615247652790589234664398973865107007807603473154982526330582357433883037349184239130013724864153)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [25962752089563983969351706162404970,309093609858368445985906953088570250123589954641234825073463796753092937711148326636181410454835006858033133936287628,3169280052007283877461758484366,281815889340086509986270030249277529999,8577361955031170357639935123791386208631885948008435073404025807165289964794106572124262197967010853426225517663723409,3644646609242095474844290686866,69610100987427435220935953506182096194664105453755728065663192870618142325845184411911466290024425633576901538295461289882,5899091891696502915648355488797764612356067004938555597767658981011264188293020,2341312180540010392155246969108659447472030,1038482426398829167845279,294727508881296651633551658858110433758533492640,6099711192260994632350838488055051479995590767166329667412729911714295094288289,124843189705146140459372778211140217572481021530817232112338978365388363445912674924339106,34400957528725801118401359754043299,4437086614293658086721343987620,69691383182590831029883487756197,3169281252668782003083959246758,291121621600943313329644225852143148967,4912455596463226243725028269992,3010969266202954032273219445493379936559017,30506536734620435123429530490544042,36348613582981044359705234965569451,29856974733472189069246165207654316,673534864514805049275773363508446775258579705183182765,68258453331946227220796005315518698742593859775246285429744621113890572400652850702051162178815382492609432892527668731823,126764632968600559536,4536115777825355249546074103731,6099014170770306659510820525373347955837774276415232043257984602838372569948084,4912455596463262281318677258166,421299992245060050651767109216814240072523894793119878108567936952,6277775275733387951613925712262623883314972777609144672186,570245937177465709180174103271535066327333459148578833920060518801436952229498911133750185712943668078233171079378493075726273,39149222196315193482619665715556694688208123276759631060374852505729294567780882629514822106174532670018561624746583455583390109114307,8533844848983805534306934725,71879655309419665438321298016600918242568475806603364816844941510135978117209192622406093985777897025834308792990126153670,583287600298283481161964550900844943497990530983850917554914859767661164198447233076282744703245081357585261684760314103570379,71879655310622155981475345606871537089236485910959986648101739135964535562922239888201669954728052397226258508855772291024,41524357311828503497881665786438613883130658471508303560895097418179846100,20743052159596560499572393733555187888656002765841273450519541455804603202357400748465546183480435419282933383572178568585176,536268514481856377415954998996639705,536268514481856377415954998996639706,14538166519778318560588722839596094034367263167410655937498958343638051692084332117402981585795792973323218553559147527504220843820556270,581401256654495242711865727891043413765365558354943397368144448716934777720220129681714878661179222939266989758696479978004463,570245937191012102962794754628167934505715302010764992800127842027025538592851387267620973623080541020838031844551268191281138,4333296491816152623456018421842570223609,401284403339866152433863183411512073937922613423482531231446755179474961893822805680124,8665784696443007611334029856680888454417693190610357886320312522849187213657409029340681315908883108886549634295635966,19778852790949178232253936828744021639312806522118053887]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 172599772965196941358697259404960564716822086713075518458506828030196572792256145772189631520348923887540038004286671369900604565759152278543922413720237435291866470903892960129594583347396184538249654773568893426419730640228982902933447069098266838494748073621351097040484339691625757246670155571014542042848827226096296008606834725419450275697077029215770622063665791213347276991983209076029971427636221923163217423450164479996393008744297019644118524237287172963938523102058489059420144164294538606935562380503054518219971063070546136758479829738440822489428795058581043633460407841196574423264920289011394377299040501771278626744154841549859779207182698614080179516206936778986538177779899364152815628051381640110587823741609249569050762824246342849795961538601224056132617633754005546226164430046330692113766099494522286653049949939168822721556213122014174329550480611896044378054515389438249482282813476644648667531415988787025055751429329363572317919395934350879358796957725682471043197989521110665658709188229573727992431539928655378928726170988519445219477036221274856009510878427544957610781976142165638777012526495160405101373640662113615907221684715829343047317763244980638312686318502733141887034423594780144567650572028935756791764655905285154305378476062693822707527994521388269936308339243220049931874391667213191957298577727396685695418057622261975360834186700274846869584830718841776040563196500083538950994894838649863078722171613875991827235841769223018854854386827277253318591093676802607581962419720453240638621306866334345655975277292106344555482491558709288886873081034519436304987245262832575950006213833841780120991609843585472465900135128852789428264936816066748236701909947795674382935588752142215971241405646693775865265363896333407337149719981731294742007423512650295501679695924139789010554237590699882198052720563671528913801992152892563299233158673171587138757303353326581718337359859889678784499194244677593925031991598083007000713259141851634162069063513366099472035819827587173628006403827701674654601324750834895037443928292716311945081960713687189345901956776055478242832838528013161431235233982850764982079957325410526231356365844680643855390481258495266175583881726728038472353766138246349580065984137242561320869287732660528248974360981696363713877474911729413146075032773255826254521838552956612198538501014017734732525336050475237921278174132175006659984565434395013595958101838317100931660818616335266683623535749796407380308222828704663851410756936161713513273864311687307787141944541216042771488829591744452736135679112384136251190091862360201967334272357380722295735099185209901187261064263644946614482894641585637450949336869312422259588673122526602793603457446314269653759281787161224698491086870145739492829555109372997096935467302166433942079352491493962914426548682032819077560470564437716106432892343477202212887662676359615044784042525586506091348612481630549190990554664606347593924719891894707446320431401813933)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [35988370805846128430336235975744103204921352,1041729053478947349438478,379773598976148625455616603730755483123104449443317918436672235687539268334202041760047649599717869607381799369767402260190568466,1393966071032206892333433952576040139661338,11010178381725551038460144660317675635588444486701069475867,8774371986013142753701330324292104277657284644360762306743767274186518573651592625181333529241435431630258657615257641,2967430405716394486055687212578685037158443,181246631905597228484180724154094885702326861013036,2967432401262328468137103725624361966477357,560908521613377895965009654595346907068260914304412700389603492598317778649328875112206237744600455246776010552994639382683694,68478272202872535618925861160705455240673532899502347086392388761910614055131503786737366039598657968265174398668739026991,20743052159596560499572395374260246154676809899864731502504560248913227889911195896310972585689340980946810958728781317120048,3022379892600743464225901963869770239234505662432441438627741443057835709334374830663432829592216106875414098389903495749855510372401,3072287947094918131698313419184345745896361529789206136980810075508898892874876091878152368902090619281167140187208760042777045213234,68942299779345924301989068346204821544552505718955801035439148826259064859003983561805338999715873898538043854853584822323,3044561250153709983102529277342914908861997159035447971229105279702752679796819835647752624841049223500193228077594724324487303634996,205805612666778890196893796861186763309151209432864218055878139005088623997976426218500678043232800523106283376417928732275319190842622713909,310488127422570156375376410154451360006095400470247673260218087059528007162683642484763804923646343312488105409574480769685937008108740662,30506001939687760614737651921854520,29856964829951874786206165037916217,40242836246231324685605836648915003,36348613619257083251618719209005116,40891863462119040783928672781082686,329669314529127012267150834990901010495,329669314529127012267150881179784618048,169926009055267285430503153809002355277826374732280354299889280987445960795788406850542827476827189608881544967130586782248312898,570245937173771771099262120845383906317944995354352608363454383176316799722850874717672322218123580616837710238052871701635147,4671454965465642123064655296411333531650669676958700026712292131459392595924808014951863596807985616379264733384228752471711916116,4671455213351541043196215642046279842234166588500492907580805804765279313947155058437504276761754265719605082519659214675703341142,21038362097420821400801095746297310694810434290263527719771460467943273894677073160806862283557096983560386679081355133429365200149278747994988637,69610099752657686901765395611008777626702269940716871138116990133803115633637570913732863635774944105039420357655792820319,69610099754912287781228275509782678999620033486997526385068977209682114966308491577842887741500095143488798312566450397280,93547390332982419612670688378171710177963742699619,5568285393234755014891561321211405997895571369850003133837438572926954168803626934933875156104171465690291926555898781799,4691530575880381931802841249019985698921,570245937198398024972008670353058306380534753982527445407684011907570811309282367748702999721652407961251989544332876826386543,362233777308130038105880238570134937713,38803199170247925010986973952662101699305592,38268636246041238886115620121220414897706667953730801058261025667347828275236193889945752154580766149328788376373796615628396481847420,20742921027254307303528217017700482822000289884311566686998203245537787953387668706298514680500728475732982162573519134761086,11010178380629424810461967471664912011051232221959120068735,7988605723606300655203000449,25962752079892577304348280902131843,212686864563100137416446630164515627140,8690642722845804485375237364079299098321490198411023232574377150702496414887161052632078213449804985893544573135855750,42188659967862248089618601730744455,395759938677602437825700818491260169333718038945833185662396936857814632824762173333640,2532094851959754309516003047177358610406165053338544991054659723750500037090812262177289643867339370666081800333681598607,183437992320896606463027765201249770146413596057748,20743132870912616713170415717444822587842359080227190646168307967527970139849931639491130759109422767820919548680380660949438,1932503741016724800592055998352359690558806798383759183697515595853598148842509283004147416374550477834825488012499017913011136378127970188209481491691058557391142446539255,2582558973801262989420944931005784337843418556555267324305972389914855514789932690171947438096809639723139948552359354879]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 28451896808379382044607430807957530131253723942895270862304154793515339112176164221106643463429455426426170225507461919328816966063503677085304193389091881783912208952902617757381194494713469707221257962475730451982833290059546011699293884760780349290494597063550061334021515551708265943070081814246392916372605566976737884394908819618584089823558888670064782398290416855141260652075291671470925556267034523378270222625238089152553022349309509136143714845682199397411605248083778836348488952512442316935151024214067568132207858687030386605168843383341325583517608759863316206983575257542624626815829689259565420412568756181085481570463719957380093604260656653769553262393119628087561253965246692672098050309884342009867077983114216818992186526758481357799790761357142476181607588373613021752398039275518500482116137463817059877744545122703853853111038251893563017694975954946574438069714136751761116000404024305844644346732357250079115518481730977195960978901670261812117293616547473724713533650391282648819467504088631884015157703042572452277797549364719439066262018272751637086125763325203996733616044656200231994776708479835212735624905283484452864764339122937514401635580700317359368235799795629707205427695740836734634966337520424318787511229607814863496213166463258337519619344072347134523578988799288251945455224828023707362737668152575187444088079754300490567776672160567315533779697323464763409831497232501748841550032900157366070361163561543923648985072051070968633278522139905060221516235936751769721547672621153960908752593456487819264061911701468199481056264456409705106531885671937417726516363539119341850856105544791310140544592778953401076818605622564684477845504845873309580768356846676244615801740342183754471602080184611028064715982167044932657051633919257403526876608265850492452590357171735273678058150260858976791833268275534210380530678359890335796771994212513813986175719530550581922981386539291167045452091421825450810702663491202698077669144789186871219234966687822033971035747814930523344406481061840210467013934355297532207634031388778220406596615368373217985278806349350545383036071678927946137226126323884706443980811977869137122182819189379871820440821181071482659189357686533404780336005106665356141609351594655618728416663966307765575843244412090642675755997051905590600777377811619777824155650366806747038747303526724750714266780060970960226972613407283906803988615734739040798964755335867850267286843385687769592783794008721273614371282983562001935527538644723279415467930222236599487397496515271679221330878067796007069789331223957311596709492729087173107667347746435174063858664448576773263072193718065803643899487213650228675244513708011438971214286975453595490158636477285890897947507057811613638843988985859255896573680609376667613779950110086572021494936446205241926002857811637579055729354206599341454818584067228831843449709714368272204520946878651157598651257362963560070140668809240594540572218148196615483207199806357282301876153251408758596337088983354238)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [20743132854905250715465820481029312982777075569147300026470246412472947210202820136325929763909191046271248199794698058048091,20743132854905250715465820481162828471794186107912601524923564754730360749298554926205452811327937082016539218456125986939485,298652467260156622977315474555640023863689060981,25962752089563983807204523095138935,11585384216542928586332998286823531896956128214710876068538974619255101183712361275417591724986457731199554364550499882369110805047255685,20743132854905250715465820481029312982777197008206856505689768284107713559403880170168510178992552295332481073034103147832310,20743132854905250715465823762172414836057129546815631057991209791647176121764500362983052526746324613941714088102326651954174,1327491774043129384564622505090389291553400815576643609422832639]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 9898779773992359098054625796320852291491728539910048327260550469905600419061919095794012001995299438876328952554461729088393813089479387402066885816265185295801129996633326503796843701698938958429536017450502901217621939528459609168169751579127803788708694559404088311516185029062958214611541741361805157966919617348457428250718413556949189616355506868779574518629823647821885884271978001316112635178322523097170129780279884934349783130969160505638283966602707978527415449406579959312527869233183990081306960258008745925209857760808616551591995389429736765663019887640423719049239252146687718276121399222614120512236265490259643612586722465738071910256087752763912075352046219254899828754933952642425291832369177765453948338747974999412120543976514271680953940686120142846514851148359077932359581062064295009087756876685032364024957716474075996259679809731184164423579938955794713263738639837252906014222344219069286077488054349773786438225465690547987037326745318297622447961419357078732452069989256180447238511318284089168391046416565613148877848549387065875841692465662869825676975041833078938456636976127792825041963781350395992996963449785244593032626065299125109208972613494524388233818647061745482935996828026716998371587626481105616562154079798710916925889813857565996835135035435079465354521482261796940161357514990059184341373543156001625248592397787016426376097813557160357965715135061971844318239692710143780034026972814439731014870199540741132052029860875428655728157190477233919654882293719769494287295572575566916287189614520227683174937663786609081983565802995514698031996293008123093589200398492438092580938349353660186925861345642709245040459081455413630083846303781707863552521139537309947983973630196060674352671136681062702468010663733660303560930469498165332198986303298600570217759111046049829435980532543584884988823821604017558511077773036382856115013587273196576532665873195646606848672586855058303939083733894962315602184577854652487641144558649592781990433144717426732314442768122605647486534518183568282670401539764211786958516828582855497619538232089380914930644526023172307582145183746798908917151349806608602005642054220334309400427540754986727628551662444917297510267117944857973916958770487349987020107402781296589386907126854411070620148822329449851544866829408559951223679100351134873787761045578760610445480856330938294634223199275830923252501432992532489840246592823517233593559393189411529843479631196756047860604214504939647336408699272948345745779057654814038999398935618196521598004848727295820567220944656457377293359583092586165330314447737630224268622899374377815108418908156689582511274281732283637435276688314832030255253727760139106411416504821673819909199035469572580796663979328284311789468926556)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2532120709827301112727761289188148557467904732561926191854667069896251586414116957871500573406021064186321087226347365443,15239491498339440472232625841951409170870053070426996381490985215795093788185805825330,8377999051908855697302773621506917658515695300579924636273785987933028302729629992903291525244265,5568285393234755014891561154304824251295923348012468256435715886606316571275022096608133094029894519265157939268803470794,2532094851959754309516002947020371736334920051067520398394824202028882439552397575490615356741303463751950307515340793291,69691372300930018442830211556812,8589247504806682855256204749,587020242497058107528312182063975297162334120707385560253260839176191868814104672387443892638660631297553477178612274432157134,69691377136633296910143003403727,69691375925493147428529279968720,38313243082525698025324901408893797280097745,38313243082525698008399644209923057177961938,38313243082525767351176026633343068502336979,21238955109477374686981714704155917781138249260830699826180146409575720881607521861306809628864961652069427057518176645522900,119096796550935879288226756241202729789978243255509926110010216392656289581383611267803765398576882553947581068438661452451458021096211719637,119096796550935877552934639712772136942406653478853214534870209008459829089716611252039683015249204436730223975396619358169754609564032017878,2532114553263832926090384370588132909724683420649361064894278131590156737943659072014332523613881776785733328393132418519,20991069220407744675734699560915094309262610919219766130123202189844771885625466663501158513069187875441520537257629651674584,20742921027254307303528217017700482822000289884325136403793500083344075692881897522696088647533408794682643794721555846637017,20742921027254307303528217017700503193853480103128838091948041832810457295954315946809017915271414016861511687965827257181687,2543225914561554627587950016754585346818599235705492071272168579004882074071987383139641475813561587801738238314661635624240487988913328203257,11403541431752700741604818201839738821212636956143061724018949802110379342267817631632875766805161961721448485531199472717797479164257791]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 606310276814674345220089758202610505355878530229006655850582141080793996359269477048105835834735488488060510011507645476872127636295435151818359052518673500733603871417020095904266217988103907072898195412435543489658599826267651537366177597854721915961572691844893064214886161421761751959680367233070274788921068238862929823608007489776969867643387646578460066529877888669719636185566634387265103345871814237839522263034686460338512491504366727950237670925854891200153842658645643498623978643697199575263245138895993170986455184176505224518049732293693421159858399376845011220456950437028129980504176869117390184941762143680345767582209202230223509664562417121629265067296566366364898560367484260023469264939940314031392998562852434436992574222888518540207226520142511134569189650426605601369574097171287508396602297196383722170012431226622109665761529754768874394802242783189088456372478832782572904154387574142736117410935925883182396800481447241568503591077005516525877672946637559134798147328807614419839325189778996964739916506452303923242766429384046585308577612463291338207137040214997991914394067583977645387984023268738900967728544697931401077134276732121936476449172294940713611495715649511634446935238252761866048855499967543743597098923379446674307897790303399268253871198479144951520750121649359809207059711466994585931968473444142188553141760610075566660520865589135108446452601856400430374357898704891013547530463133170758893171396909323925454655383200552896616518829759866473546822154143213162480478631446699704250657350638209964649925221569342920896573647520808333675087940729464851824429840515875624602788793517018153208451340338579818740052686510702063568519447671909785898437594849983788830964979243243212675123676046416491430124860556405509684481637203578529214663956125604477367030134483131001148460191588968717653578545440143166621801707253276799779548879269683602303931085895480612399672087712865039371372424960279751971311253865313803159378116089480527075890930953570190198182522486006539489439221756138772498152244561330282300704065070198544211013671927625792839862438558891101525023480516924625655166962150913813332683928179035869029695260762579838788989590273274716471044531072087157386872945811883162943175320397981284040861098940631359934188780429385492374094296309573007007278840817009800488778114831940655161702167568354098694881384129295747162306547736851097683598659099810245521691066762644816016917833882018965886531093530450179849267884989860108465131506585365825524990496616467337843214312415502130675699780449343540804156775901846717869721840932796957086047363718744948403078957029368743981695446527570039626670429803743260281874311799262485602031306176466169326460769474577625153331917491989334426267203007522199255790671079045205297383982845793652512767056289520040789971083648436947710164875381533032704397612)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [69610099753709833978848072897103264934063892928981176920027917435879981988884000556984208218446681256315796736614099691186,575864912907257270516296735431851590586488511904523461516196586710422806746482817507073168070245522284001405368927140746208952,69610099752657686901765395611008777626702269940716871138116990133803115633637570913732863635774944105039420357655792821995,368942857983489192410388423323946562390258086669327603394153950022558062397380191550196158860142952029687689376202730783801190131,368943106131682346899944447663012040687437436553117817229085070995595382235317916445942664741376225038212286541921375981316187893,208782744048216921076484024964905265838329260342912687816426883988838703478262126131366320830244862499052841232831341592276960999123223422715,3066742608285120673124652135504500800786227519356718224538865377315015662460586685718977931507907435313229004444240848708201842059009,205805612633502115252793994647795999265616745329537433041513900132994804954149648237422242286521286934515957944332075327461203270852417791747,169926009055267285430503153809002355277826374853823158141896627381275597601025122671229021809111723228435430662460716337915340549,169926009055267285430503153809002355277826374732391523752587570609481244429571489689024736658822260964223044449962601984045459207,46359081906268142755812573697601987683936482444803855824350433435355094788729420683414427761743371142299062531759030833096459,4671454717448589931370315014735890284933835358402905007456477693668391980879572037762241870312978462084435968122272954828799977228,11403541431752700741604817600539421036019332413826382105132979623645228598034511274367399399773053574789674853471000718228541248653862671,69610099753409220528253022243933411417674857789477089553767652492429448744527877801769538337683327784522546342626012014356,316585083884871457014492097755054978341702351118031780382756215879262778418665423411588877175750379688800859641145571105567354713773549347,581468334650776150121645207440128962175169314549909956915937386563650533316118779580642533054605541029888537788639159521486632,1344011896296258296781063657258440197182714910965081904,291121621620745518254949870534413461297,11403541431752700741604817600539421036019332397529099162265169828968627012353210014148664888069327644518376172462746907748056124761417529,570245997723575585045735662039364840389909857494756059282957542529737808251629871229647098358860785756168579896494247607641915,21452968954481838555238097906021877675596245614462676634104010687864321449799006943363485792261781599966566979237549436116899671083009873939638083,570245997723576637192812744716650934877217219117744323588739453457039885117985117659290349703443457493319856272873205914511236,8304010537043683658104749283096639887859145256819581037145134521673335270004344673507575725823746751168129535980971912,8414828679471043130889284083378293801685932023517765105898739096872776362486680578352178349665610576407898177203709834,570245997723573480714840722840215590374314775131784279461004371247586410036519157349021870408901805068427571063599429094320013,69610107143990903407573330424782111842103762497464989062381287223789261239805814754428556904728431821583482539761549289360,38268557044264541959186703072696650277184982340711752762026711759213609476149431113712645148410075766935935247029129137015818654164884,93547211823567016050057723370925050792959122974616,313496019309999899755598941942910085127340826399785642755660153582633684817281183982042133848799728902974767093061828154075279094846695325,38268674830556247156067237884143371394695723022500707363006186748935038704154990535765291383339453348836123462169087845297759281325983,38268557045999834075715133665571100991318807388486546418574840664449215731689258764750125733923273320657492475405880606737118330464201,21038361724189008907152212147334246683029991444240521480644047378566515647133153634831257066832660153793323884894666809759083990265195606449432529,95279699800245054051905886629940085731835847165429096991205414909782894899119006518632773025157390840891639117315444557470418954455754057696,2967432401262328450003216431404924345886689,2568168339500235102499493739875953413568804814774840057165833538085578959114138749766766519667828173014662516786330187821830993828891135682552,6358476830239700121303438397304924539719394786474894180788191413716982828954844095830972688044457400556482188928275104358127367317310935485294020816469568000511560493055]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 193199085485329235387043952676800694242641596942545576765539344211369112304544112141505492200002528992068013362800455934326044666713581616160857735010258300414920568542894155096157431608589347392449338023630078430976512785121072670166470649143899932673952472843068754455696147861459878657574221580366823522491567084158165856446295057674955000625091781875879208134447994424004745850455380980443011243504617288804988329212071234431984894598628238445004921774022997902358309761796357479993382268328524529178051429106816243991502484244592803494860039103823934927274081790297718059950203898879440185152832652433140287998046117779019828159602395030948009822146897139772022222408918693731848813437373703627039518238009698640916188298677528068163594213603744639118808093664107873028065199502097644485637243688312571533612567094487489703052942406139687129654043074420824522314163042088715670629148608595154659615966532420701705285382316172004271267273488450634680321662143866358405631630705645765150738073745746901246070952087697038896778727992557594209594949530932377547874222301971495659968406460750477605682014993794757732409026098633979506395843104087450614932662775645881939756117835213002536865744038825795846351864391994825590869225683845565691641699074190926353434369055705468964091825420563988485100499163002406144007466185418599688435080652656780976830206244629471637963003578857591670761698851695995139854809717051522826250621933827950273800796217888444185357357993741189149822859765768840521685190579205227456323478145904959826415556720097449008852496899697803790066148332428802179546622184452868822078108629120505015903753531532811288811765253153262191266740319255652089567842617298409716431821623709198164429316692271600305701139225374570034175815318796680942195373081016976162801785960178137619616888620983045035495203107850138195274276438971048112458092264792273661100619863421656733486648105939484331648731556734322649008736072348711009815845226985192345637469938673815187180439447908576823447482718417753258636573845488759824692507654765181503340141206247930651559830219838661900848564147309342617494620843881995332703174215952129063466240228077527942429061309242036299030700174707972735412906643992244766626603131137519176627157095674753340973530176412572463073559624450732329186606748262991876066388501353497417531374232396542407023092106056748802437124842580571307610590767204634675824210544265837844867229723664535256135827371493825267298881805384990943376187914235175064200190746001638677525064198345845438320042561895561205572503688933354107241232962349154324109952189645263741796744697179417928163106862588225130054749468914412774829325045002439696183813413858901437137888322270218412916052197674394540682633528374530343530481962477095495653768810949304484406391960510076668839774085871787471669041275623120823890465597501420215229174578217682106903841175104102941613971669303284905254197053883904794536818206852571034568706142464271127423358813541994900652863902873354301819020212599272890745636719466787950513830617530130903875229143310215331798860743975446783030189776975830446804289821673740955933977213918245817180)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [37731153547164116941581991373278438590205568988151875031686728549406661307537152019112606750779868132687023810806]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 247 s12 10240 (Replay.Compact.unpack 247 10240 8250469724040093836479385813569324786475295300849924359387105554978749383069126623866504659333222790305055658907328495455285550637785954561458314374687699605971868358235345641862090646921999158161482931497716274297626507336606287268979825431469245860395803582238373424835563339987873533000696402759366556749281525014390143851358960039911516561568118192334737150591288131780927116735260915386098201537476515254719505776987493265306161110191564429049513020419063505646767613562105681129110110616324927215121035876868469233939296937728139983332758369194693201773201172671688091252006698338044359209001472371820159638869733649892709118358110471463239493919331156104573241086669075176411401375604241269427686196495668686381118279159271708926085450254454174886459882026327600416448982539613114668742994468461316232336059429576584935113856605123077195992339359752130482505429627649435942546626595003002892418719976153684141894014685667148709826866498539276833275433697474268499440617222539488382967786067509613776834036155269404962844779848816974731639889603502308524172301571363907626979836054393496130293573351666418266656737897825750574267286322342781516580943860873535786399130731063287851435504240266199621381316048478386524099123175234411420564309594481778389072036134681124061369963066383933409639300083526611909627907493179279295902421464866697292540560822938209224299604204848224)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503058265652414389573746264046861450059392611524097947313033241936004696 := by
  have h := step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))) 10486
  rw [show get s13 10486 = 3618503058265652414389573746264046861450059392611524097947313033241936004696 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503058265652414389573746264046861450059392611524097947313033241936004696)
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
    (b102 : f 102 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503058265652414389573746264046861450059392611524097947313033241936004696 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503058265652414389573746264046861450059392611524097947313033241936004696 : Nat).testBit z.val → z.val=3 ∨ z.val=4 ∨ z.val=6 ∨ z.val=9 ∨ z.val=10 ∨ z.val=19 ∨ z.val=25 ∨ z.val=27 ∨ z.val=34 ∨ z.val=40 ∨ z.val=45 ∨ z.val=53 ∨ z.val=66 ∨ z.val=99 ∨ z.val=103 ∨ z.val=106 ∨ z.val=123 ∨ z.val=131 ∨ z.val=155 ∨ z.val=158 ∨ z.val=169 ∨ z.val=173 ∨ z.val=181 ∨ z.val=201 ∨ z.val=205 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b5,b9,b12,b13,b17,b20,b22,b26,b33,b49,b51,b53,b61,b65,b77,b79,b84,b86,b90,b100,b102,b112,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j14.mpr trivial)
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
