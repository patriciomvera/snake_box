import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 124802288115811)) (leaf 41743278143)) (.fork (.fork (leaf 4972590) (leaf 1030033819615609698666218192928)) (leaf 35737953542169))) (.fork (.fork (.fork (leaf 4366867) (leaf 139103322218701)) (leaf 455724622579)) (.fork (leaf 56335047) (leaf 89619258433539)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 136904835670185)) (leaf 53823291506)) (.fork (.fork (leaf 54876693) (leaf 1228113899115955198964373258352)) (leaf 68725987057693))) (.fork (.fork (.fork (leaf 4456873) (leaf 767577834835439091427274178582)) (leaf 470624609051)) (.fork (leaf 57645927) (leaf 107211444477955))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,(incC true 16 32 7 (by decide +kernel))⟩,⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 26 52 8 (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 132506789159081)) (leaf 48453926946)) (.fork (.fork (leaf 53942691) (leaf 1129071441200555326253214793800)) (leaf 53332555767837))) (.fork (.fork (.fork (leaf 4424185) (leaf 140204444672215)) (leaf 463107498759)) (.fork (leaf 56924943) (leaf 99517413531813)))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 138003407855771)) (leaf 447939044063)) (.fork (leaf 55777923) (leaf 69826572574823))) (.fork (.fork (.fork (leaf 4489697) (leaf 911196409186092210184164016176)) (leaf 476933612333)) (.fork (leaf 58384695) (leaf 119311307415701))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(incC true 21 42 7 (by decide +kernel))⟩,⟨(monoC true 23 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 11 22 4 (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 30 61 11 (by decide +kernel))⟩,⟨(endC h 26 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 130303738617901)) (leaf 44025258081)) (.fork (.fork (leaf 5218911) (leaf 1064700371882249584611865772078)) (leaf 47830836387863))) (.fork (.fork (.fork (leaf 4407779) (leaf 139105067032699)) (leaf 458812007165)) (.fork (leaf 56679153) (leaf 96211495673871)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 137997233119291)) (leaf 440556167885)) (.fork (.fork (leaf 55237185) (leaf 2431034422976244434814670925645829369170640906)) (leaf 69823216672815))) (.fork (.fork (.fork (leaf 4473315) (leaf 841863303177095435342177665044)) (leaf 473711993635)) (.fork (leaf 58039191) (leaf 114912723574861))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩,(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 18 37 8 (by decide +kernel))⟩,⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩,(incC true 6 13 4 (by decide +kernel))⟩,⟨⟨(monoC true 14 5 (by decide)),(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 28 56 9 (by decide +kernel))⟩,⟨(monoC true 29 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 134702591025205)) (leaf 51407077454)) (.fork (.fork (leaf 54516201) (leaf 1168690358751333830316596068440)) (leaf 67624059232283))) (.fork (.fork (.fork (leaf 4440517) (leaf 140204578889967)) (leaf 466194883345)) (.fork (leaf 57252663) (leaf 103915459813421)))) (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 138004750229731)) (leaf 452637237995)) (.fork (leaf 56007327) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 4522465) (leaf 990414901474535384244131266576)) (leaf 30238650343447)) (.fork (leaf 58384767) (leaf 121510599237829))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 38 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(incC true 23 47 8 (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 14 28 6 (by decide +kernel))⟩,⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(endC h 62 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 127008827564131)) (leaf 42951385169)) (.fork (.fork (leaf 5021748) (leaf 1049843277800734667185862017064)) (leaf 35738356211743))) (.fork (.fork (.fork (leaf 4407723) (leaf 139104664461493)) (leaf 457201197817)) (.fork (leaf 56498907) (leaf 95111044505643)))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 136905641205941)) (leaf 435857973953)) (.fork (.fork (leaf 55056939) (leaf 1247920940039705221736103870584)) (leaf 68727329169461))) (.fork (.fork (.fork (leaf 4456953) (leaf 792339658304644129070137147440)) (leaf 472101184289)) (.fork (leaf 57842559) (leaf 110512261111943))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 25 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 17 35 7 (by decide +kernel))⟩,⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨⟨(monoC true 13 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel))⟩,(incC true 27 55 8 (by decide +kernel))⟩,⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 133606032564323)) (leaf 50467438656)) (.fork (.fork (leaf 54335955) (leaf 1138976170883411369896696709196)) (leaf 62125695688749))) (.fork (.fork (.fork (leaf 4440469) (leaf 140204578791547)) (leaf 464584073995)) (.fork (leaf 57088803) (leaf 101716972740661)))) (.fork (.fork (.fork (.fork (leaf 4276565) (leaf 138004481663099)) (leaf 451026428647)) (.fork (leaf 55941783) (leaf 72019286728707))) (.fork (.fork (.fork (leaf 4497955) (leaf 945862961526514563876414799934)) (leaf 11545476112387)) (.fork (leaf 58384725) (leaf 121509793341517))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 22 44 7 (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 13 26 5 (by decide +kernel))⟩,⟨(monoC true 18 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 131403384971311)) (leaf 47245819920)) (.fork (.fork (leaf 53582199) (leaf 1084492905179650891422031331382)) (leaf 52232238784583))) (.fork (.fork (.fork (leaf 4424105) (leaf 140200551768223)) (leaf 461496689413)) (.fork (leaf 56859399) (leaf 97318389293101)))) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 138001260109979)) (leaf 443375084243)) (.fork (leaf 55417431) (leaf 69825498701903))) (.fork (.fork (.fork (leaf 4489627) (leaf 846815668756404478836625522758)) (leaf 475322802985)) (.fork (leaf 58383297) (leaf 118210990497927))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel))⟩,(incC true 20 41 6 (by decide +kernel))⟩,⟨(monoC true 23 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 8 16 3 (by decide +kernel))⟩,⟨(monoC true 15 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 136901614280873)) (leaf 52615184480)) (.fork (.fork (leaf 54696447) (leaf 1188499817268455153417690808416)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 4440549) (leaf 703197093815532109814848192524)) (leaf 467671458581)) (.fork (leaf 57449295) (leaf 105014032031887)))) (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 138005152948451)) (leaf 454248047345)) (.fork (leaf 56171187) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 4538825) (leaf 1015176725534081272640691126410)) (leaf 34636696870935)) (.fork (leaf 39192829977) (leaf 123709085556937))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel))⟩,(carry (missingC h 47 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩,(incC true 24 49 8 (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 125908377215173)) (leaf 42682916941)) (.fork (.fork (leaf 5014110) (leaf 1049843277505555235159850156072)) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4407707) (leaf 139104127590573)) (leaf 456932729593)) (.fork (leaf 56367819) (leaf 91819355463811)))) (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 136905372803241)) (leaf 54494462076)) (.fork (.fork (leaf 55024167) (leaf 1247920940039696207939779362936)) (leaf 68726792233005))) (.fork (.fork (.fork (leaf 4456921) (leaf 792339658304644129070137081888)) (leaf 470893077275)) (.fork (leaf 57809787) (leaf 109411541508227))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bothC h 37 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,(incC true 17 35 5 (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 13 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(incC true 26 52 10 (by decide +kernel))⟩,⟨(monoC true 28 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 132507057627309)) (leaf 49796268086)) (.fork (.fork (leaf 54303183) (leaf 1129071441495734758279360872520)) (leaf 56628540203047))) (.fork (.fork (.fork (leaf 4432411) (leaf 140204578398331)) (leaf 464315605771)) (.fork (leaf 57056031) (leaf 100615985488007)))) (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 138003676356763)) (leaf 448207512287)) (.fork (leaf 55810695) (leaf 69826975162455))) (.fork (.fork (.fork (leaf 4489723) (leaf 935920755438411884356153589818)) (leaf 478410187567)) (.fork (leaf 58384717) (leaf 120407194820635))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 11 22 6 (by decide +kernel))⟩,⟨(monoC true 17 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,(incC true 31 62 11 (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 130304007577645)) (leaf 45501833335)) (.fork (.fork (leaf 53188935) (leaf 1074605100974805312646807699506)) (leaf 48929945346057))) (.fork (.fork (.fork (leaf 4407803) (leaf 139105067229307)) (leaf 460154348287)) (.fork (leaf 56711925) (leaf 96217938911367)))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 137997233135739)) (leaf 442032743119)) (.fork (leaf 55384659) (leaf 69823350956087))) (.fork (.fork (.fork (leaf 4473337) (leaf 841863304062557166928214392852)) (leaf 473980461859)) (.fork (leaf 58203051) (leaf 114912724066449))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 19 38 7 (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(incC true 7 14 4 (by decide +kernel))⟩,⟨(monoC true 15 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 134705544077493)) (leaf 51944013910)) (.fork (.fork (leaf 54663675) (leaf 1178595087991454503742496538716)) (leaf 67626072694811))) (.fork (.fork (.fork (leaf 4440533) (leaf 693292364427837485998026178580)) (leaf 467402990357)) (.fork (leaf 57285435) (leaf 103915996995637)))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 138005018534011)) (leaf 453979579121)) (.fork (leaf 56138415) (leaf 85216110829595))) (.fork (.fork (.fork (leaf 4530727) (leaf 990414902064898750246649135120)) (leaf 31339772813337)) (.fork (leaf 38118957065) (leaf 123709085524113))))) :=
  ⟨⟨⟨⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 15 31 5 (by decide +kernel))⟩,⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 128108474425541)) (leaf 43488321625)) (.fork (.fork (leaf 5218380) (leaf 1054795642494563965795006758954)) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 4407731) (leaf 139105066262651)) (leaf 458543538941)) (.fork (leaf 56531679) (leaf 95119231787051)))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 137997098901563)) (leaf 437468783299)) (.fork (.fork (leaf 55204413) (leaf 1252872095844639916863203786938)) (leaf 68727732084845))) (.fork (.fork (.fork (leaf 4473257) (leaf 822053845287203943693542785036)) (leaf 472369652513)) (.fork (leaf 58006419) (leaf 112713163448397))))) :=
  ⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(incC true 18 37 6 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel))⟩,(incC true 4 8 3 (by decide +kernel))⟩,⟨⟨(monoC true 14 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 134702322065461)) (leaf 51004375112)) (.fork (.fork (leaf 54483429) (leaf 1158785629363652716749034913876)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4440493) (leaf 140204578889919)) (leaf 464852542219)) (.fork (leaf 57219891) (leaf 102814739554331)))) (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 138004481728715)) (leaf 452368769771)) (.fork (leaf 55974555) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4506025) (leaf 980510172086854270676569718796)) (leaf 18143619768329)) (.fork (leaf 58384743) (leaf 121510062301261))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,(carry (missingC h 35 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,(incC true 22 44 9 (by decide +kernel))⟩,⟨(monoC true 25 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 29, 77, 93] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide)) (by decide +kernel))⟩,⟨(endC h 50 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 132505178579145)) (leaf 48051224604)) (.fork (.fork (leaf 53762445) (leaf 1084509830362490931464203714614)) (leaf 53330676293657))) (.fork (.fork (.fork (leaf 4424137) (leaf 140203907735727)) (leaf 461765157637)) (.fork (leaf 56892171) (leaf 97318390276241)))) (.fork (.fork (.fork (.fork (leaf 4243829) (leaf 138001528610971)) (leaf 443643552467)) (.fork (leaf 55450203) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 4489643) (leaf 886434585716887172541300916262)) (leaf 476665144109)) (.fork (leaf 58384669) (leaf 119311039013061))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 13 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 8 16 5 (by decide +kernel))⟩,⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩,(incC true 30 61 9 (by decide +kernel))⟩,⟨(endC h 13 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 136904298930377)) (leaf 53286355050)) (.fork (.fork (leaf 54843921) (leaf 1198399711211152762293703704676)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 4456849) (leaf 757673105447744466510940487698)) (leaf 470356140827)) (.fork (leaf 57613155) (leaf 105014166282395)))) (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 139100905971885)) (leaf 455456154355)) (.fork (leaf 56302275) (leaf 87420906365063))) (.fork (.fork (.fork (leaf 4555259) (leaf 1030024147065341137164166103072)) (leaf 35736342749209)) (.fork (leaf 40132468775) (leaf 123709890928845))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,(incC true 26 52 6 (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨(monoC true 20 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 125907840344261)) (leaf 42280214599)) (.fork (.fork (leaf 4972718) (leaf 1049828770395719859609753681960)) (leaf 35737953558581))) (.fork (.fork (.fork (leaf 4407687) (leaf 139104127393965)) (leaf 455858856691)) (.fork (leaf 56351433) (leaf 91818818592899)))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 136904835899561)) (leaf 54225993848)) (.fork (.fork (leaf 54893079) (leaf 1242968575345848894931856703606)) (leaf 68725987057749))) (.fork (.fork (.fork (leaf 4456905) (leaf 792339658304644127970357018656)) (leaf 470758843163)) (.fork (leaf 57662313) (leaf 109411004637315))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,(incC true 16 32 8 (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 59 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 132506789388457)) (leaf 49259331630)) (.fork (.fork (leaf 53959077) (leaf 1129071441495734758279226654792)) (leaf 53332555767885))) (.fork (.fork (.fork (leaf 4424189) (leaf 140204577906811)) (leaf 463241732871)) (.fork (leaf 57039645) (leaf 99517815234611)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 138003542139035)) (leaf 448073278175)) (.fork (leaf 55794309) (leaf 69826975162423))) (.fork (.fork (.fork (leaf 4489713) (leaf 921101138278652443468940214356)) (leaf 478275953455)) (.fork (leaf 58384705) (leaf 120406925860891))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel))⟩,(incC true 31 62 10 (by decide +kernel))⟩,⟨(endC h 31 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 130303738880045)) (leaf 44562194537)) (.fork (.fork (leaf 53002939) (leaf 1064700371882249584611865968782)) (leaf 47832447000599))) (.fork (.fork (.fork (leaf 4407799) (leaf 139105067163771)) (leaf 460020114175)) (.fork (leaf 56695539) (leaf 96211495673899)))) (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 137997233119323)) (leaf 441898509007)) (.fork (leaf 55253571) (leaf 69823350956079))) (.fork (.fork (.fork (leaf 4473317) (leaf 841863304062557165278745624596)) (leaf 473846227747)) (.fork (leaf 58186665) (leaf 114912724033613))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (bothC h 51 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 2 4 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 19 38 6 (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 7 14 3 (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 134702859460661)) (leaf 51809779796)) (.fork (.fork (leaf 54532587) (leaf 1178586625400023222798062420060)) (leaf 67624193450011))) (.fork (.fork (.fork (leaf 4440525) (leaf 140204713140347)) (leaf 466329117457)) (.fork (leaf 57269049) (leaf 103915460059181)))) (.fork (.fork (.fork (.fork (leaf 4292991) (leaf 138005018271867)) (leaf 452771472107)) (.fork (leaf 56122029) (leaf 85216110813211))) (.fork (.fork (.fork (leaf 4522489) (leaf 990414902064831194602836918288)) (leaf 31338296188937)) (.fork (leaf 58399683) (leaf 123705863954577))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 41 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,(incC true 23 47 9 (by decide +kernel))⟩,⟨(monoC true 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩,⟨(monoC true 19 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 28] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 128108474212521)) (leaf 43219853397)) (.fork (.fork (leaf 5021876) (leaf 1049843277800734667185996234792)) (leaf 35738356211759))) (.fork (.fork (.fork (leaf 4407727) (leaf 139104933028021)) (leaf 457335431929)) (.fork (leaf 56515293) (leaf 95118829920301)))) (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 136905775325399)) (leaf 437334549187)) (.fork (.fork (leaf 55073325) (leaf 1247920940039705221737177612408)) (leaf 68727732019293))) (.fork (.fork (.fork (leaf 4465183) (leaf 807196750615330164414538596358)) (leaf 472235418401)) (.fork (leaf 57990033) (leaf 112711552868493))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bothC h 41 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 25 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(incC true 17 35 8 (by decide +kernel))⟩,⟨(monoC true 21 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(incC true 4 8 2 (by decide +kernel))⟩,⟨⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 3, 99] (by decide)) (by decide +kernel))⟩,(incC true 27 55 9 (by decide +kernel))⟩,⟨(monoC true 29 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 133606435217507)) (leaf 50601672770)) (.fork (.fork (leaf 54352341) (leaf 1138976170883411369896697168012)) (leaf 62126769446957))) (.fork (.fork (.fork (leaf 4440475) (leaf 140204578857083)) (leaf 464718308107)) (.fork (leaf 57105189) (leaf 101717107974313)))) (.fork (.fork (.fork (.fork (leaf 4276567) (leaf 138004481728683)) (leaf 451160662759)) (.fork (leaf 55958169) (leaf 72020360470531))) (.fork (.fork (.fork (leaf 4506001) (leaf 965653078595662189055595044870)) (leaf 13745036271621)) (.fork (leaf 58384737) (leaf 121509793800269))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,(incC true 13 26 6 (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,⟨(endC h 47 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 585) (leaf 132505178546321)) (leaf 47380054034)) (.fork (.fork (leaf 53746059) (leaf 1084509830362490931463398277174)) (leaf 53328528777241))) (.fork (.fork (.fork (leaf 4424109) (leaf 140202833862815)) (leaf 461630923525)) (.fork (leaf 56875785) (leaf 97318390046765)))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 138001394393243)) (leaf 443509318355)) (.fork (leaf 55433817) (leaf 69825498701911))) (.fork (.fork (.fork (leaf 4489633) (leaf 871577492225609516479488393248)) (leaf 475457037097)) (.fork (leaf 58384665) (leaf 119310502125765))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,(incC true 20 41 7 (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(monoC true 15 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(incC true 29 59 11 (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4211015) (leaf 136903762026697)) (leaf 52883652708)) (.fork (.fork (leaf 54712833) (leaf 1193447346517305449837751713954)) (leaf 68723570810925))) (.fork (.fork (.fork (leaf 4440573) (leaf 742796666782183246296282071052)) (leaf 467805692693)) (.fork (leaf 57465681) (leaf 105014032031895)))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 138005287166179)) (leaf 455321920243)) (.fork (leaf 56187573) (leaf 85218258542619))) (.fork (.fork (.fork (leaf 4555177) (leaf 1025081454921766890906921844766)) (leaf 35736342732825)) (.fork (leaf 39729766433) (leaf 123709085573325))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 16 32 4 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 125908377247941)) (leaf 42686259806)) (.fork (.fork (leaf 5014111) (leaf 1049843277800703140339202981928)) (leaf 35738356146207))) (.fork (.fork (.fork (leaf 4407711) (leaf 139104396091565)) (leaf 457066963705)) (.fork (leaf 56482521) (leaf 92918464454791)))) (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 136905641074869)) (leaf 54628696190)) (.fork (.fork (leaf 55040553) (leaf 1247920940039705215139034103928)) (leaf 68727060930605))) (.fork (.fork (.fork (leaf 4456951) (leaf 792339658304644129070137147424)) (leaf 471966950177)) (.fork (leaf 57826173) (leaf 109412615250051))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 13 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(incC true 27 55 7 (by decide +kernel))⟩,⟨(monoC true 28 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 132507057823917)) (leaf 50064736314)) (.fork (.fork (leaf 54319569) (leaf 1138976170883397857448144502860)) (leaf 56630687948871))) (.fork (.fork (.fork (leaf 4440461) (leaf 140204578660475)) (leaf 464449839883)) (.fork (leaf 57072417) (leaf 100616656707719)))) (.fork (.fork (.fork (.fork (leaf 4276531) (leaf 138004481400955)) (leaf 450892194535)) (.fork (leaf 55827081) (leaf 72018749857795))) (.fork (.fork (.fork (leaf 4489725) (leaf 940910596906454227163330347068)) (leaf 7147429601283)) (.fork (leaf 58384719) (leaf 120409073868827))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 22 44 6 (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 13 26 4 (by decide +kernel))⟩,⟨(monoC true 17 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,⟨(endC h 38 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 130307497500845)) (leaf 46843117578)) (.fork (.fork (leaf 53565813) (leaf 1079557465668652625655670014100)) (leaf 48930482233353))) (.fork (.fork (.fork (leaf 4424081) (leaf 139105067245805)) (leaf 460288582399)) (.fork (leaf 56728311) (leaf 96218610196615)))) (.fork (.fork (.fork (.fork (leaf 4243763) (leaf 138001260044443)) (leaf 442166977231)) (.fork (leaf 55401045) (leaf 69825364418639))) (.fork (.fork (.fork (leaf 4489617) (leaf 846815668756404478836625424406)) (leaf 475188568873)) (.fork (leaf 58219437) (leaf 114912858317001))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 7 14 5 (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(incC true 29 59 9 (by decide +kernel))⟩,⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 134705544192197)) (leaf 52212482138)) (.fork (.fork (leaf 54680061) (leaf 1188499817268455153417153937504)) (leaf 67626206978075))) (.fork (.fork (.fork (leaf 4440541) (leaf 698225385127853240133640929290)) (leaf 467537224469)) (.fork (leaf 57432909) (leaf 103916265447477)))) (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 138005018599603)) (leaf 454113813233)) (.fork (leaf 56154801) (leaf 85218258296859))) (.fork (.fork (.fork (leaf 4538779) (leaf 1000319630567095617528907464724)) (leaf 33538661785629)) (.fork (leaf 39058595863) (leaf 123709085556881))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (missingC h 44 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,(incC true 24 49 7 (by decide +kernel))⟩,⟨(monoC true 26 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,(incC true 15 31 6 (by decide +kernel))⟩,⟨(monoC true 19 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 129207986053219)) (leaf 43756789853)) (.fork (.fork (leaf 5218508) (leaf 1059748007188411278803332268172)) (leaf 40133852209157))) (.fork (.fork (.fork (leaf 4407735) (leaf 139105066770555)) (leaf 458677773053)) (.fork (leaf 56548065) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 4227453) (leaf 137997098901595)) (leaf 440421933773)) (.fork (.fork (leaf 55220799) (leaf 1257824460501553204927940493436)) (leaf 69823216607263))) (.fork (.fork (.fork (leaf 4473289) (leaf 827006209981051255601953816590)) (leaf 473577759523)) (.fork (leaf 58022805) (leaf 113812943986823))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 45 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 37 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 18 37 7 (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 6 13 3 (by decide +kernel))⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(incC true 28 56 8 (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 657) (leaf 134702322573365)) (leaf 51272843340)) (.fork (.fork (leaf 54499815) (leaf 1168683104938148213610415063128)) (leaf 67623924949019))) (.fork (.fork (.fork (leaf 4440501) (leaf 140204578889951)) (leaf 466060649233)) (.fork (leaf 57236277) (leaf 102815008776219)))) (.fork (.fork (.fork (.fork (leaf 4292893) (leaf 138004616012003)) (leaf 452503003883)) (.fork (leaf 55990941) (leaf 83022725570691))) (.fork (.fork (.fork (leaf 4522457) (leaf 990405230067978467210733617168)) (leaf 29140078338053)) (.fork (leaf 58384753) (leaf 121510062301381))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel))⟩,(incC true 23 47 7 (by decide +kernel))⟩,⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 14 28 5 (by decide +kernel))⟩,⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,⟨(endC h 55 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 132506252353737)) (leaf 48185458718)) (.fork (.fork (leaf 53926305) (leaf 1119161876109595754168954421316)) (leaf 53332287332377))) (.fork (.fork (.fork (leaf 4424165) (leaf 140204444672183)) (leaf 462973264647)) (.fork (leaf 56908557) (leaf 97318524526761)))) (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 138003407790235)) (leaf 443777786579)) (.fork (leaf 55761537) (leaf 69826438291535))) (.fork (.fork (.fork (leaf 4489645) (leaf 911196409186092210183895384112)) (leaf 476799378221)) (.fork (leaf 58384685) (leaf 119311039013063))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel))⟩,(incC true 21 42 6 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 8 16 6 (by decide +kernel))⟩,⟨(monoC true 17 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 136904298930389)) (leaf 53689057392)) (.fork (.fork (leaf 54860307) (leaf 1228113899115946189564484649072)) (leaf 68725718556701))) (.fork (.fork (.fork (leaf 4456865) (leaf 762606125262424593148619816980)) (leaf 470490374939)) (.fork (leaf 57629541) (leaf 105015642808479)))) (.fork (.fork (.fork (.fork (leaf 4358523) (leaf 139103053717709)) (leaf 455590388467)) (.fork (leaf 56318661) (leaf 87421576536091))) (.fork (.fork (.fork (leaf 4563499) (leaf 1030033819615609697566438064160)) (leaf 35737416622125)) (.fork (leaf 41206341687) (leaf 124801751244899))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(incC true 26 52 7 (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(monoC true 20 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 124802288115811)) (leaf 41743278143)) (.fork (.fork (leaf 4972590) (leaf 1030033819615609698666218192928)) (leaf 35737953542169))) (.fork (.fork (.fork (leaf 4366867) (leaf 139103322218701)) (leaf 455724622579)) (.fork (leaf 56335047) (leaf 89619258433539)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 136904835670185)) (leaf 53823291506)) (.fork (.fork (leaf 54876693) (leaf 1228113899115955198964373258352)) (leaf 68725987057693))) (.fork (.fork (.fork (leaf 4456873) (leaf 767577834835439091427274178582)) (leaf 470624609051)) (.fork (leaf 57645927) (leaf 107211444477955))))) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 132506789159081)) (leaf 48453926946)) (.fork (.fork (leaf 53942691) (leaf 1129071441200555326253214793800)) (leaf 53332555767837))) (.fork (.fork (.fork (leaf 4424185) (leaf 140204444672215)) (leaf 463107498759)) (.fork (leaf 56924943) (leaf 99517413531813)))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 138003407855771)) (leaf 447939044063)) (.fork (leaf 55777923) (leaf 69826572574823))) (.fork (.fork (.fork (leaf 4489697) (leaf 911196409186092210184164016176)) (leaf 476933612333)) (.fork (leaf 58384695) (leaf 119311307415701)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 130303738617901)) (leaf 44025258081)) (.fork (.fork (leaf 5218911) (leaf 1064700371882249584611865772078)) (leaf 47830836387863))) (.fork (.fork (.fork (leaf 4407779) (leaf 139105067032699)) (leaf 458812007165)) (.fork (leaf 56679153) (leaf 96211495673871)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 137997233119291)) (leaf 440556167885)) (.fork (.fork (leaf 55237185) (leaf 2431034422976244434814670925645829369170640906)) (leaf 69823216672815))) (.fork (.fork (.fork (leaf 4473315) (leaf 841863303177095435342177665044)) (leaf 473711993635)) (.fork (leaf 58039191) (leaf 114912723574861))))) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 134702591025205)) (leaf 51407077454)) (.fork (.fork (leaf 54516201) (leaf 1168690358751333830316596068440)) (leaf 67624059232283))) (.fork (.fork (.fork (leaf 4440517) (leaf 140204578889967)) (leaf 466194883345)) (.fork (leaf 57252663) (leaf 103915459813421)))) (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 138004750229731)) (leaf 452637237995)) (.fork (leaf 56007327) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 4522465) (leaf 990414901474535384244131266576)) (leaf 30238650343447)) (.fork (leaf 58384767) (leaf 121510599237829))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 127008827564131)) (leaf 42951385169)) (.fork (.fork (leaf 5021748) (leaf 1049843277800734667185862017064)) (leaf 35738356211743))) (.fork (.fork (.fork (leaf 4407723) (leaf 139104664461493)) (leaf 457201197817)) (.fork (leaf 56498907) (leaf 95111044505643)))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 136905641205941)) (leaf 435857973953)) (.fork (.fork (leaf 55056939) (leaf 1247920940039705221736103870584)) (leaf 68727329169461))) (.fork (.fork (.fork (leaf 4456953) (leaf 792339658304644129070137147440)) (leaf 472101184289)) (.fork (leaf 57842559) (leaf 110512261111943))))) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 133606032564323)) (leaf 50467438656)) (.fork (.fork (leaf 54335955) (leaf 1138976170883411369896696709196)) (leaf 62125695688749))) (.fork (.fork (.fork (leaf 4440469) (leaf 140204578791547)) (leaf 464584073995)) (.fork (leaf 57088803) (leaf 101716972740661)))) (.fork (.fork (.fork (.fork (leaf 4276565) (leaf 138004481663099)) (leaf 451026428647)) (.fork (leaf 55941783) (leaf 72019286728707))) (.fork (.fork (.fork (leaf 4497955) (leaf 945862961526514563876414799934)) (leaf 11545476112387)) (.fork (leaf 58384725) (leaf 121509793341517)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 131403384971311)) (leaf 47245819920)) (.fork (.fork (leaf 53582199) (leaf 1084492905179650891422031331382)) (leaf 52232238784583))) (.fork (.fork (.fork (leaf 4424105) (leaf 140200551768223)) (leaf 461496689413)) (.fork (leaf 56859399) (leaf 97318389293101)))) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 138001260109979)) (leaf 443375084243)) (.fork (leaf 55417431) (leaf 69825498701903))) (.fork (.fork (.fork (leaf 4489627) (leaf 846815668756404478836625522758)) (leaf 475322802985)) (.fork (leaf 58383297) (leaf 118210990497927))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 136901614280873)) (leaf 52615184480)) (.fork (.fork (leaf 54696447) (leaf 1188499817268455153417690808416)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 4440549) (leaf 703197093815532109814848192524)) (leaf 467671458581)) (.fork (leaf 57449295) (leaf 105014032031887)))) (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 138005152948451)) (leaf 454248047345)) (.fork (leaf 56171187) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 4538825) (leaf 1015176725534081272640691126410)) (leaf 34636696870935)) (.fork (leaf 39192829977) (leaf 123709085556937)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 125908377215173)) (leaf 42682916941)) (.fork (.fork (leaf 5014110) (leaf 1049843277505555235159850156072)) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4407707) (leaf 139104127590573)) (leaf 456932729593)) (.fork (leaf 56367819) (leaf 91819355463811)))) (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 136905372803241)) (leaf 54494462076)) (.fork (.fork (leaf 55024167) (leaf 1247920940039696207939779362936)) (leaf 68726792233005))) (.fork (.fork (.fork (leaf 4456921) (leaf 792339658304644129070137081888)) (leaf 470893077275)) (.fork (leaf 57809787) (leaf 109411541508227))))) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 132507057627309)) (leaf 49796268086)) (.fork (.fork (leaf 54303183) (leaf 1129071441495734758279360872520)) (leaf 56628540203047))) (.fork (.fork (.fork (leaf 4432411) (leaf 140204578398331)) (leaf 464315605771)) (.fork (leaf 57056031) (leaf 100615985488007)))) (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 138003676356763)) (leaf 448207512287)) (.fork (leaf 55810695) (leaf 69826975162455))) (.fork (.fork (.fork (leaf 4489723) (leaf 935920755438411884356153589818)) (leaf 478410187567)) (.fork (leaf 58384717) (leaf 120407194820635)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 130304007577645)) (leaf 45501833335)) (.fork (.fork (leaf 53188935) (leaf 1074605100974805312646807699506)) (leaf 48929945346057))) (.fork (.fork (.fork (leaf 4407803) (leaf 139105067229307)) (leaf 460154348287)) (.fork (leaf 56711925) (leaf 96217938911367)))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 137997233135739)) (leaf 442032743119)) (.fork (leaf 55384659) (leaf 69823350956087))) (.fork (.fork (.fork (leaf 4473337) (leaf 841863304062557166928214392852)) (leaf 473980461859)) (.fork (leaf 58203051) (leaf 114912724066449))))) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 134705544077493)) (leaf 51944013910)) (.fork (.fork (leaf 54663675) (leaf 1178595087991454503742496538716)) (leaf 67626072694811))) (.fork (.fork (.fork (leaf 4440533) (leaf 693292364427837485998026178580)) (leaf 467402990357)) (.fork (leaf 57285435) (leaf 103915996995637)))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 138005018534011)) (leaf 453979579121)) (.fork (leaf 56138415) (leaf 85216110829595))) (.fork (.fork (.fork (leaf 4530727) (leaf 990414902064898750246649135120)) (leaf 31339772813337)) (.fork (leaf 38118957065) (leaf 123709085524113))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 128108474425541)) (leaf 43488321625)) (.fork (.fork (leaf 5218380) (leaf 1054795642494563965795006758954)) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 4407731) (leaf 139105066262651)) (leaf 458543538941)) (.fork (leaf 56531679) (leaf 95119231787051)))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 137997098901563)) (leaf 437468783299)) (.fork (.fork (leaf 55204413) (leaf 1252872095844639916863203786938)) (leaf 68727732084845))) (.fork (.fork (.fork (leaf 4473257) (leaf 822053845287203943693542785036)) (leaf 472369652513)) (.fork (leaf 58006419) (leaf 112713163448397))))) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 134702322065461)) (leaf 51004375112)) (.fork (.fork (leaf 54483429) (leaf 1158785629363652716749034913876)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4440493) (leaf 140204578889919)) (leaf 464852542219)) (.fork (leaf 57219891) (leaf 102814739554331)))) (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 138004481728715)) (leaf 452368769771)) (.fork (leaf 55974555) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4506025) (leaf 980510172086854270676569718796)) (leaf 18143619768329)) (.fork (leaf 58384743) (leaf 121510062301261)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 132505178579145)) (leaf 48051224604)) (.fork (.fork (leaf 53762445) (leaf 1084509830362490931464203714614)) (leaf 53330676293657))) (.fork (.fork (.fork (leaf 4424137) (leaf 140203907735727)) (leaf 461765157637)) (.fork (leaf 56892171) (leaf 97318390276241)))) (.fork (.fork (.fork (.fork (leaf 4243829) (leaf 138001528610971)) (leaf 443643552467)) (.fork (leaf 55450203) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 4489643) (leaf 886434585716887172541300916262)) (leaf 476665144109)) (.fork (leaf 58384669) (leaf 119311039013061))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 136904298930377)) (leaf 53286355050)) (.fork (.fork (leaf 54843921) (leaf 1198399711211152762293703704676)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 4456849) (leaf 757673105447744466510940487698)) (leaf 470356140827)) (.fork (leaf 57613155) (leaf 105014166282395)))) (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 139100905971885)) (leaf 455456154355)) (.fork (leaf 56302275) (leaf 87420906365063))) (.fork (.fork (.fork (leaf 4555259) (leaf 1030024147065341137164166103072)) (leaf 35736342749209)) (.fork (leaf 40132468775) (leaf 123709890928845))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 125907840344261)) (leaf 42280214599)) (.fork (.fork (leaf 4972718) (leaf 1049828770395719859609753681960)) (leaf 35737953558581))) (.fork (.fork (.fork (leaf 4407687) (leaf 139104127393965)) (leaf 455858856691)) (.fork (leaf 56351433) (leaf 91818818592899)))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 136904835899561)) (leaf 54225993848)) (.fork (.fork (leaf 54893079) (leaf 1242968575345848894931856703606)) (leaf 68725987057749))) (.fork (.fork (.fork (leaf 4456905) (leaf 792339658304644127970357018656)) (leaf 470758843163)) (.fork (leaf 57662313) (leaf 109411004637315))))) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 132506789388457)) (leaf 49259331630)) (.fork (.fork (leaf 53959077) (leaf 1129071441495734758279226654792)) (leaf 53332555767885))) (.fork (.fork (.fork (leaf 4424189) (leaf 140204577906811)) (leaf 463241732871)) (.fork (leaf 57039645) (leaf 99517815234611)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 138003542139035)) (leaf 448073278175)) (.fork (leaf 55794309) (leaf 69826975162423))) (.fork (.fork (.fork (leaf 4489713) (leaf 921101138278652443468940214356)) (leaf 478275953455)) (.fork (leaf 58384705) (leaf 120406925860891)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 130303738880045)) (leaf 44562194537)) (.fork (.fork (leaf 53002939) (leaf 1064700371882249584611865968782)) (leaf 47832447000599))) (.fork (.fork (.fork (leaf 4407799) (leaf 139105067163771)) (leaf 460020114175)) (.fork (leaf 56695539) (leaf 96211495673899)))) (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 137997233119323)) (leaf 441898509007)) (.fork (leaf 55253571) (leaf 69823350956079))) (.fork (.fork (.fork (leaf 4473317) (leaf 841863304062557165278745624596)) (leaf 473846227747)) (.fork (leaf 58186665) (leaf 114912724033613))))) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 134702859460661)) (leaf 51809779796)) (.fork (.fork (leaf 54532587) (leaf 1178586625400023222798062420060)) (leaf 67624193450011))) (.fork (.fork (.fork (leaf 4440525) (leaf 140204713140347)) (leaf 466329117457)) (.fork (leaf 57269049) (leaf 103915460059181)))) (.fork (.fork (.fork (.fork (leaf 4292991) (leaf 138005018271867)) (leaf 452771472107)) (.fork (leaf 56122029) (leaf 85216110813211))) (.fork (.fork (.fork (leaf 4522489) (leaf 990414902064831194602836918288)) (leaf 31338296188937)) (.fork (leaf 58399683) (leaf 123705863954577))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 128108474212521)) (leaf 43219853397)) (.fork (.fork (leaf 5021876) (leaf 1049843277800734667185996234792)) (leaf 35738356211759))) (.fork (.fork (.fork (leaf 4407727) (leaf 139104933028021)) (leaf 457335431929)) (.fork (leaf 56515293) (leaf 95118829920301)))) (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 136905775325399)) (leaf 437334549187)) (.fork (.fork (leaf 55073325) (leaf 1247920940039705221737177612408)) (leaf 68727732019293))) (.fork (.fork (.fork (leaf 4465183) (leaf 807196750615330164414538596358)) (leaf 472235418401)) (.fork (leaf 57990033) (leaf 112711552868493))))) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 133606435217507)) (leaf 50601672770)) (.fork (.fork (leaf 54352341) (leaf 1138976170883411369896697168012)) (leaf 62126769446957))) (.fork (.fork (.fork (leaf 4440475) (leaf 140204578857083)) (leaf 464718308107)) (.fork (leaf 57105189) (leaf 101717107974313)))) (.fork (.fork (.fork (.fork (leaf 4276567) (leaf 138004481728683)) (leaf 451160662759)) (.fork (leaf 55958169) (leaf 72020360470531))) (.fork (.fork (.fork (leaf 4506001) (leaf 965653078595662189055595044870)) (leaf 13745036271621)) (.fork (leaf 58384737) (leaf 121509793800269)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 585) (leaf 132505178546321)) (leaf 47380054034)) (.fork (.fork (leaf 53746059) (leaf 1084509830362490931463398277174)) (leaf 53328528777241))) (.fork (.fork (.fork (leaf 4424109) (leaf 140202833862815)) (leaf 461630923525)) (.fork (leaf 56875785) (leaf 97318390046765)))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 138001394393243)) (leaf 443509318355)) (.fork (leaf 55433817) (leaf 69825498701911))) (.fork (.fork (.fork (leaf 4489633) (leaf 871577492225609516479488393248)) (leaf 475457037097)) (.fork (leaf 58384665) (leaf 119310502125765))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211015) (leaf 136903762026697)) (leaf 52883652708)) (.fork (.fork (leaf 54712833) (leaf 1193447346517305449837751713954)) (leaf 68723570810925))) (.fork (.fork (.fork (leaf 4440573) (leaf 742796666782183246296282071052)) (leaf 467805692693)) (.fork (leaf 57465681) (leaf 105014032031895)))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 138005287166179)) (leaf 455321920243)) (.fork (leaf 56187573) (leaf 85218258542619))) (.fork (.fork (.fork (leaf 4555177) (leaf 1025081454921766890906921844766)) (leaf 35736342732825)) (.fork (leaf 39729766433) (leaf 123709085573325)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 125908377247941)) (leaf 42686259806)) (.fork (.fork (leaf 5014111) (leaf 1049843277800703140339202981928)) (leaf 35738356146207))) (.fork (.fork (.fork (leaf 4407711) (leaf 139104396091565)) (leaf 457066963705)) (.fork (leaf 56482521) (leaf 92918464454791)))) (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 136905641074869)) (leaf 54628696190)) (.fork (.fork (leaf 55040553) (leaf 1247920940039705215139034103928)) (leaf 68727060930605))) (.fork (.fork (.fork (leaf 4456951) (leaf 792339658304644129070137147424)) (leaf 471966950177)) (.fork (leaf 57826173) (leaf 109412615250051))))) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 132507057823917)) (leaf 50064736314)) (.fork (.fork (leaf 54319569) (leaf 1138976170883397857448144502860)) (leaf 56630687948871))) (.fork (.fork (.fork (leaf 4440461) (leaf 140204578660475)) (leaf 464449839883)) (.fork (leaf 57072417) (leaf 100616656707719)))) (.fork (.fork (.fork (.fork (leaf 4276531) (leaf 138004481400955)) (leaf 450892194535)) (.fork (leaf 55827081) (leaf 72018749857795))) (.fork (.fork (.fork (leaf 4489725) (leaf 940910596906454227163330347068)) (leaf 7147429601283)) (.fork (leaf 58384719) (leaf 120409073868827)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 130307497500845)) (leaf 46843117578)) (.fork (.fork (leaf 53565813) (leaf 1079557465668652625655670014100)) (leaf 48930482233353))) (.fork (.fork (.fork (leaf 4424081) (leaf 139105067245805)) (leaf 460288582399)) (.fork (leaf 56728311) (leaf 96218610196615)))) (.fork (.fork (.fork (.fork (leaf 4243763) (leaf 138001260044443)) (leaf 442166977231)) (.fork (leaf 55401045) (leaf 69825364418639))) (.fork (.fork (.fork (leaf 4489617) (leaf 846815668756404478836625424406)) (leaf 475188568873)) (.fork (leaf 58219437) (leaf 114912858317001))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 134705544192197)) (leaf 52212482138)) (.fork (.fork (leaf 54680061) (leaf 1188499817268455153417153937504)) (leaf 67626206978075))) (.fork (.fork (.fork (leaf 4440541) (leaf 698225385127853240133640929290)) (leaf 467537224469)) (.fork (leaf 57432909) (leaf 103916265447477)))) (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 138005018599603)) (leaf 454113813233)) (.fork (leaf 56154801) (leaf 85218258296859))) (.fork (.fork (.fork (leaf 4538779) (leaf 1000319630567095617528907464724)) (leaf 33538661785629)) (.fork (leaf 39058595863) (leaf 123709085556881))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 129207986053219)) (leaf 43756789853)) (.fork (.fork (leaf 5218508) (leaf 1059748007188411278803332268172)) (leaf 40133852209157))) (.fork (.fork (.fork (leaf 4407735) (leaf 139105066770555)) (leaf 458677773053)) (.fork (leaf 56548065) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 4227453) (leaf 137997098901595)) (leaf 440421933773)) (.fork (.fork (leaf 55220799) (leaf 1257824460501553204927940493436)) (leaf 69823216607263))) (.fork (.fork (.fork (leaf 4473289) (leaf 827006209981051255601953816590)) (leaf 473577759523)) (.fork (leaf 58022805) (leaf 113812943986823))))) (.fork (.fork (.fork (.fork (.fork (leaf 657) (leaf 134702322573365)) (leaf 51272843340)) (.fork (.fork (leaf 54499815) (leaf 1168683104938148213610415063128)) (leaf 67623924949019))) (.fork (.fork (.fork (leaf 4440501) (leaf 140204578889951)) (leaf 466060649233)) (.fork (leaf 57236277) (leaf 102815008776219)))) (.fork (.fork (.fork (.fork (leaf 4292893) (leaf 138004616012003)) (leaf 452503003883)) (.fork (leaf 55990941) (leaf 83022725570691))) (.fork (.fork (.fork (leaf 4522457) (leaf 990405230067978467210733617168)) (leaf 29140078338053)) (.fork (leaf 58384753) (leaf 121510062301381)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 132506252353737)) (leaf 48185458718)) (.fork (.fork (leaf 53926305) (leaf 1119161876109595754168954421316)) (leaf 53332287332377))) (.fork (.fork (.fork (leaf 4424165) (leaf 140204444672183)) (leaf 462973264647)) (.fork (leaf 56908557) (leaf 97318524526761)))) (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 138003407790235)) (leaf 443777786579)) (.fork (leaf 55761537) (leaf 69826438291535))) (.fork (.fork (.fork (leaf 4489645) (leaf 911196409186092210183895384112)) (leaf 476799378221)) (.fork (leaf 58384685) (leaf 119311039013063))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 136904298930389)) (leaf 53689057392)) (.fork (.fork (leaf 54860307) (leaf 1228113899115946189564484649072)) (leaf 68725718556701))) (.fork (.fork (.fork (leaf 4456865) (leaf 762606125262424593148619816980)) (leaf 470490374939)) (.fork (leaf 57629541) (leaf 105015642808479)))) (.fork (.fork (.fork (.fork (leaf 4358523) (leaf 139103053717709)) (leaf 455590388467)) (.fork (leaf 56318661) (leaf 87421576536091))) (.fork (.fork (.fork (leaf 4563499) (leaf 1030033819615609697566438064160)) (leaf 35737416622125)) (.fork (leaf 41206341687) (leaf 124801751244899))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h ori sub fit),(bLLLLR h ori sub fit)⟩,⟨(bLLLRL h ori sub fit),(bLLLRR h ori sub fit)⟩⟩,⟨⟨(bLLRLL h ori sub fit),(bLLRLR h ori sub fit)⟩,⟨(bLLRRL h ori sub fit),(bLLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bLRLLL h ori sub fit),(bLRLLR h ori sub fit)⟩,⟨(bLRLRL h ori sub fit),(bLRLRR h ori sub fit)⟩⟩,⟨⟨(bLRRLL h ori sub fit),(bLRRLR h ori sub fit)⟩,⟨(bLRRRL h ori sub fit),(bLRRRR h ori sub fit)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h ori sub fit),(bRLLLR h ori sub fit)⟩,⟨(bRLLRL h ori sub fit),(bRLLRR h ori sub fit)⟩⟩,⟨⟨(bRLRLL h ori sub fit),(bRLRLR h ori sub fit)⟩,⟨(bRLRRL h ori sub fit),(bRLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bRRLLL h ori sub fit),(bRRLLR h ori sub fit)⟩,⟨(bRRLRL h ori sub fit),(bRRLRR h ori sub fit)⟩⟩,⟨⟨(bRRRLL h ori sub fit),(bRRRLR h ori sub fit)⟩,⟨(bRRRRL h ori sub fit),(bRRRRR h ori sub fit)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr_0 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xdb41c083c1002e006c00682170436087c110822b048e044c08a824b022e046c129825b024e04bc09b813f028e053c0ab827d02c205ac0ba817f031200d40fa81f905ca07540e7855702160e842a9845b08ba123c239846707ce1164120823d046e0b4c15381c103360b0c0d281b3035e06a415f819f037a0aac167818d030605e40b781650502056c0a9814b028604ec099812b04be095c2ae821d049e094412a811904ba093409482490262086409c839d028205240a8815904fe058c144816d045a05dc0c0818b055206740d382b9036208ec160840b037e0b4416c82430872112428480c101da032c07a80a9015e03cc28b8545087613da2aec0010016001c009800500220d9c1b4836b061e10241b683810782005c10b821b043e088411582470226045412581170236094c12d8127025e04dc09f8147029e055c13e81f50aae042408583a105ee157412184390abe08ec29d82b7057202440d8819d014a0b041548099037e062c1688181039a05dc0e9816d05c6058c14381e304fe08b413a84410452142418082fb0732130a2afc4430abd1576000800b000a0d9c1b4836b05ce0ba41b683810782085c10d821f044208ac1238113022a092c08b811b04a6096c093812f026e04fc0a3814f006a0b940ea855702120b6416b82d103a60b7c0df82e3048a0b040ee81e30362069c0ce82a9031606040bb816d02c609fc13a822906020bec26184b905fe0cf4080810d040d157e000800b000a0044174836d002e006c00681f503f2155c08583a10892157c06480f3019603d405480af017203b428b850909ee10541cf853d0206101c08782068abf0004005800700260014008836706d20dac17482eb08120db41c08017003600740108033001a085c10d821f0442044c0fa81f90aae042c1d0854b0a8a0854225855f02a205240a08139026204a412e8255023a0464126824904320e7428480990182033405280cb01d2023c04980a9015e02e406b80db0a86145c0ff83a709ee146421f83e106de14f420984ef03f614022afc00100160c3c1e0822b02b209dc13f822902c60a2417d816d045a05dc0c0829b0316157c15882a88aa700040058009002a003c0038013000a00441b3836906d60bac18783ff08020db41c083c1002e085c10d821f044208ac1238113022a092c08b811b04a6096c093812f026e04fc0a3803503ea0b940ea81cf0aae042408583a1044e09bc0ac827f02c605b40bb81810316064c0cd81a5035e154c2318465092211d42348461048208f416982bf038206f416182cf036606a40cf8197031e06140bd817102ce0a0c0ae82730296050c09d81330256097c12b855d033a0abc0ca818d03060a6c0bc816f02ca0a24140822d02b609dc138822902920c140a08139026204a412e8255023a093c08c821d049a0bec1248219073a156c0e682d705a2090c0df843908820b0428481b101da0adc07a823b01e6157a2adc247006a0b940e982df05c609140ee81e30ab5157e0008009000e004c17382e9061a0ffc200802b0aae042408584490a8a083421e843b047208cc19084b9008e01bc0288075008201a4272834909a91576000800b000a00441b3836905d20c34175830f06da0f0400b802b042e086c1158247022600d40fa82e503aa155c084810b0742069c15c81b104760b040df82d1039a0b640e982df04860b8c1228439088611240ee81e303d20cec2ad828102ca0a2c0b7822d02f2060c14e818d032a0ac42ae821d04a20464126824904320e7428480ed01ea03cc2a2820d087a10ec11c823306860d2426a455d80020b9c174801d0aba12e40fd831b047210f429c854501c203a406a455d86820cfc11c8233087a10142a2852d0192032c05a455b8002002c002836706d20dac17382e906da0e0410b821b043e088408981150496045c2ab810902b609dc138822902920c040a08139026204a412e8255049e087417d84b909860cf417f810d0202081a2a9c0010016003c0038013000a00441b38369061e10041b683c1002e08ac123803503ea0b940ea8553036a155c084810b0742155411b84f90aa2067404280ab01b203dc17b81a7014a032c07480ff0362026405080c701a203f42ac842b081e090411d82bb0572067c0d982ab037206340df818305a205e40e682d902de074c121816505120b8c21c8281045a078c13b84410452142417d83010732130a2acc00100160054003801300220ffc200840907020f0400b8033048e00d40fa82e503aa155c08583a1047a0b040df85590482153429d82d109120b6412184390886141c2a58545074e085422585428ab300540038013061e091c01a82e503aa154c0da8557021611e423d842904760aec15c819f03660aac161818d0382060c0e3817905b205bc1218289087208b4220854a8aaf041c08245558002002c001800f06ce0da41b5836d07020f0410b821b043e08841158113022a092c08b811b04a6096c093812f026e04fc0a38195031a060c0bc816f02ca0a040ad85550292050409c81310252097412a824f043a0dcc1bb8227046e09bc1548159031609fc0c0816302ee05b22aac0010016000c00783c1045605441388159044e09fc1bd8163046e05b41548177031606022a9c00700260ffc2008247006a0b940ea81cf0392070c0dd82c5038208f4169842b0481) (ReplayFast.packedGroup 5 0x6bc2aa8245057e06f416781cb0abe090c21c855c8aab00040058009002a000c007836706d20dac1b683810782085c10d821f044208ac08981150496045c2a9837b075a0dcc10e824f04aa09740948131027205040a4815102b209fc2498491046e155427c819d010a02ac06c80f7034e029406580e901fe06c404c80a1018e034407e85588abb00040058009002a000c007800500220d9c1b4836b061e0db41c083c1002e007410b821b043e08841158247022604541258117006a07d417285570212042c1d08553075a0cc41998373043a093c12a825d025204c409c8141029205440ac827f02c605b40bb81810316064c0cd82dd05be0b8c0e681e305a206fc16081b1034e0adc0ce82af047606542aa8443031a118c232818302f205bc0b28289050208b413b82290602131c26481fb063a0e6411c8509087a14e406680e901c1157e0048015048e00d41728553089a157c16b849105be09122a9c0010016002400a8003001e001c009836706d20dac1ff840106da0e041e082170436087c110822b0226045412581170aae042c2a983e3089e0ddc10e824f04aa09740948131027205040a4815102b209fc0b1816d02ee06040c58193033606940d7855b0476103c214855d047a090421c82bf048606f42af82ce8ab7002400a800700260ffc2008247006a0b9415b81b10ab6090424a8473085609142aa823d05be06740e682b9038e06cc0e082c28ab7002400a800700260ffc123803505ca07540e782d30382156c11e849308ce09142aa82df033a073415c82d1036606fc0dc455b80120054123803505ca0b0416181bf03660b4415c81cd033a0b7c2aa848f04891576003801307fe10042078429047a090415f81bd059e157c12184430ab9157e0048015048e00d417281d505b20b5c16882df037e0914160848f036215540d3819c8abb00040058009002a003c0038013002210241b683c1002e00cc1158247006a07d4172855702160e84224855d02b60a040b2816f02f2060c0c68195033a069c0d882c1037e0b440e682df048a123c27c80850156029406580990142031c283854b0a8a0e9c10a844b0a851576000800b00120054007801106ce0da41b582e905d60c3c1b68381002e006c00682170436087c1108247022600d40fa81f905ca155c08583a102a609c40a582270286116c24784590276091409982df0256073412f82d104ae06fc12882c1023206c412681a70492067410c8195073a06342848183018203b40bc80cb01ea05bc05480af01e60a2428b8545045a10ec27b45538002002c00480150006003c003801300220d9c1b4836b05d20bac18783ff0802)) (q (ReplayFast.packedGroup 3 0x45c2a9844d06e60874127825504ba04a40988139028205240a8815904fe058c0b681770302062c0c9819b0aaa08f42ab824108ea10a42ad823a8aab00040058009002a000c007800700260d9c1b4836b06da0e041e082170436087c110822b0226045412581170aa611341b9821d049e095412e8129026204e40a0814902a2056413f816302da05dc0c0818b0326066c234840f0ab608ea2abc0010016002400a8003001e0d9c1b4836b06da0e041e082170436087c110822b0226045412581170aae042c2a9844d06e60874127825504ba04a40988139028205240a8815904fe058c0b681770302062c0c9819b034a) (ReplayFast.packedGroup 1 0x40058009002a000c007800700260d9c1b4836b07fe10041b683810782085c10d821f044208ac08981150496)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_0 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_0).2 = 0x14000000000000001000002005000048141000090000000040000010042000220 := by rfl
theorem last_0 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x14000000000000001000002005000048141000090000000040000010042000220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_0 ok_0
set_option maxRecDepth 65536 in
private def pr_1 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x89c27c826f010a03dc0ac80a501fe09fc04c80fd0a9a103c11d82bb033e0aac0c6818302f205bc0b28289050208b413b84410452158c17e83010732130a2adc0010016002400a8003001e001c009800500220d9c1b4836b05d60dc41ff836d07020f0410b821b043a088411581130aca042422d846708b208f416181b30352067c155818d030605e40b781650502156c2ac839d07320864124824d02320944091825d025204c409c81410292054413b822905fa0c04261455b8002002c001800f06ce0da41b5830f06e20db41c083c1042e086c10e82210456044c08a824b022e093c090825b024e04bc09b813f028e053c0ab827d0886110411d822d05720a1c0ce816d055205dc0c581808ab300040058003001e001c009800500220d9c1b4836b05d20c3c1b8840906da0e041e080170036003410b821b043a08841158113022a092c08b824f0242096c093812f026e04fc0a3814f03ea07e42b2810b0742142404c80c101da029406580f5012202a405780b901e614ec22485170a8a13dc21d83e1045a14f4144841704fe043c13a82070452040417e82ff060e13122aac0010016002400a8003001e001c009801106ce0da41b582eb061e0dc41ba837907fe0db41c083c1042e086c10e82210456091c08981150496045c127812104b6049c0978137027e051c0a7815704fa05840b5817502fe06242b28109021606fc2aa819d032a06340c1817902de0594140815b0ab208dc15382a90ab6066c0c5829f03c606940c082e3035e05dc0e9816d02c60a1c13f822d02b209d40a8826f0452052411382fd060205042338139047a04c416082bf025206c40de82c904ba0adc167812304760b5c128840b0486046421c824d049208641ce85608ab300040058009002a000c0078007002600441b3836906d60bac187837106ea0ffc1b683810782085c10d821d044208ac1238113022a092c08b824f0242096c093812f026e04fc0a385650212042c23483e7047a089c160826f04e206c40ac8277029209a413f82290282058c14482fd060204e40b6822d026205dc094818104ba062c1508123032609440cd8119034a0adc12681af0476092415f840b043206f4164839d059e158421c83ab0486089416b830903a6131c0f182e28ac30004002801105d2005c00d802b048e07d40fc856502160e8428480cd01da03a407a80e301e6158419584c300e2078c03a82e300ca074c16b82430892152c2a2844b041a08d418884b48ac300442b08427047d154e000800b00120054001800f000e004c002801106ce0da41b582e905d60c3c1b8837506f20ffc200840906da0e041e08017003600ac10b821b043a08841158113022a092c08b824f0242096c093812f026e04fc0a381f503f21594084810b074213940208051008a01342a981bf0aaa06740ca818d030605e40b781650502056c2ad823708d20f9c2ac8227045209bc13882fd06020c140ac814904d2131c261827f02820c2418382f907320a2409c8225020212d41168131074e0eac103820d0252140c087825d013203ec09180a501fe094404880f9023214ec126840b0806092429183d50431156e000800b0006003c002801106ce0da41b5837106da0e041e0821704360874110822b022604541258117049e048412d8127025e04dc09f8147029e055c13e816102d605d40bf81890aca042408583a1054e0aa40cd818b034a06040d7817702da058c13f827504520bf41808305098e130c18383990202156c08782068aa700040058009002a003c0038013002210241b683810782005c0198247006a07d4172856502160e840e285530aba0b4412181cd08720b7c12284930922122c27c80850156036405280cb01d2026405080c701a214ec221854b0a0e151410a844b074e150a2b2c1070209158e008801703ea142c28483970742040c08581048ac308fc20d853e8abf001c00983ff0802091c01a82e503aa073c0e481c303760b140e0823d05a610ac120455d8012005400380130802091c01a82e5091e11cc122824105be0734168455b8002002c00480150006003c0038013000a00441b3836906d60c3c1b8837507fe0db41c083c1002e085c10d821d044208ac08981150496045c127812104b6049c0978137027e051c0a7815704fa07d40df8555033a0aa40c5818102ee05b40b1828704fe08b40ac827502a209bc114814904d2089c19583010282119c2638263047a0c2411182bf044a0e5c16483ab0a0608fc06684250842107407480e30a7d155e000800b00120054001800f000e004c1b3836906d60dc41ba83ff06da0e041e0821704360874110822b022604541258117049e048412d8127025e04dc09f814708e610ac113823d04de0b0c0ac81b304fe155c0b1818b02da06040bb45598002002c00480150006003c003801306ce0da41b5837106ea10041b683810782085c10d821d044208ac1238113022a092c08b824f0242096c093812f026e04fc0a3803505ca124423a83e7048a090411382df04de073413b82d1050206fc0b2855502de06740bc8195031a060a2aac1a70aaa06c22abc009002a000c007800700260de423a8429046e08ec15482b903391556003801307fe06e416081b3047a0ae4207823a8aa7002400a800700261004123803505ca075416b82d905be0b4412284950481) (ReplayFast.packedGroup 4 0x11040b782890459154e000800b00120054001800f000e004c002836706d20dac174830d061e0dc41ba83ff08020db41c083c10056085c10d821d044208ac1238113022a092c08b824f0242096c093812f026e04fc0a3803505ca07540e785650212042c12082d30382154c246833b0aaa0b440e682d903a6090c171843903b6078c0f4855b08d20f9c11e8227058609bc0d98159035209fc0cf8163032e05b40c78177030a06040bd818b02e2064c0b3819b0506158c2b0822904ee0a040b2828b02de08b40bc844103060a742ac818d041a10ec21e819504660ac41a48239068613522b0c00100060014174801b005607e42b2810905fa0c0426184c706560be425a820d0ab21114221823f04760b2c15b82c103611566000800b000e004c008840907020f0400b81f50aca042c1d08509013203b405280f5012203cc29d84490a89158e000800b0006003c002801106ce0da41b582eb06e20db41c082170436087411081130aca04241ce839904320924126811904a2048c12e8129026204e40a0814904e209e411482fd0602130a2adc00100160054001800f000e004c002801106ce0da41b5830f06e20dd41bc836d07020f0410b821b043a08841158113022a092c08b824f0242096c093812f026e04fc0a3855f036a159408482370ab6)) (q (ReplayFast.packedGroup 2 0xd9c1b4836b061e0dc41ba837906da0e041e0821704360874110822b048e044c08a824b022e093c090825b024e04bc09b813f028e00d417281d50abe06d42b2810b0aa611e423d847508e610a42ab823709f2089c11d81c1010a09bc15d81c7014a05640cf82d9014209fc1558243031a10e40c1854b02f2) (ReplayFast.packedGroup 0 0x40058009002a000c00780070026)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_1 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_1).2 = 0x14000000000000001000002005000048141000090000000040000010082000220 := by rfl
theorem last_1 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x14000000000000001000002005000048141000090000000040000010082000220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_1 ok_1
set_option maxRecDepth 65536 in
private def pr_2 : ReplayFast.Prog := (q (ReplayFast.packedGroup 5 0xae4098819f056208ec09c8197088612140a0818f02920614138817b02b605c4140816705160a0c116815d04f209cc114814b04d60c04182814304ca157417f84c909860c2c18e822504720e9c21e85070a8a03b407a80f28abb004400b8247006a07d417281d50aae042c1d0855905b2090c21c81010446081c1cb810f0a0e100c060853d019602e22a9c0010016001c009800500220d9c1b4836b061e0ffc200836d07020f0400b82170432086c110822b048e044c124824d023200d40fa82e503aa073c2aa819d034e06c42ab810902160e842ac81cd05b2074c12182e30872078c2ad824105a607042a9823b08861124207823d05820b0c16581b30352067c155818d030605e40b7816505120a04116815b04ee09c4114814906020c140a08139026204a412e812304a2087417d84c307320cac17f8509047e04040608427040e032c08780b9080614f22a9c0010016002400a8007002600141b3836906d60b9c17483ff08020db41c083c1042e086410d82210456091c0898249049a046401a82e503aa073c2a981b50aaa06742ab81090ab207340e982df05c607740f1855b04820b4c0e082bb0572067c0d982ab0586063411e8183092605e4122816f06760594140815b04ee09c411481490602050409c8131025209740918251043a0bec25c84c3067a0bfc0868101040d156e000800b00120054001800f000e004c002801106ce0da41b5830f06da0e041e083af07ca005c10b8219043608841158247022609241268119023a048412d8127025e04dc09f8147006a07d417281d50aa606d42ab810902160e842ac81cd05b2074c16f824305c610e40f1847908f6125421482450476113c226833b057608dc113819f04de0aac0ac818d04fe060c0bc816f02ca0a24140822d02b609dc22082710452152c0a48269060203cc0a080f504c603b42838509072e0e9c1cc8223044a0c2c2644559800e004c1ff84010aaa06740d381b1038e07042ac823d05820b0c0df81b305a20ae41208429047515660038013080215540ce842b081e090411d82d1057206fc0dc81b28aaf041c08245558002002c001800f06ce0da41b5836d07020f041d783e5042e086410d82210456044c124824d02320474090825b024e04bc09b813f028e06540c6818302f205bc0b2828102b615540a48141027204c4094825d0246094410e837306ee089c11b826f055205640c5827f0302058c0bb816c8aab00040058003001e0f041d783e5045605441388159044e09fc1bd8163046e05b41548177031606022a9c00700260ffc2008247006a0b940ea81cf0392070c0dd82c5038208f4169842b0481) (q (ReplayFast.packedGroup 3 0x8dc122821d0926122c128823d02460b0c12e81b3025206a415c8131033e08ec09c82ab088612140a0818d0292060c0a8817902b205bc13f816505120a04116815b04ee054c114814b060213240a182ff04ca15722a9c0010016002400a8003001e001c009800500220d9c1b4836b061e0ffc200836d07020f041f28017042e086410d82210456091c0898249049a046408e812104b6049c0978137027e051c01a81f505ca07540e78555033a155c084810b074215640e682d903a60b7c12182e30872078c2ad824105a60704137815904fe154c11b844f06ee091410e84930916094411e8123058609740d981290352) (ReplayFast.packedGroup 2 0x800b00120054001800f000e004c002801106ce0da41b5830f07fe10041b6838107820ebc1f282170432086c110822b048e044c124824d023200d417281d5039e15540ce85570212042c2ac81cd05b2074c16f824305c6078c2ad824105a607042a9822706f60cc4199844d06e6)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_2 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_2).2 = 0x14000000000000001000002009001048141000090000000040000010002010220 := by rfl
theorem last_2 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x14000000000000001000002009001048141000090000000040000010002010220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_2 ok_2
set_option maxRecDepth 65536 in
private def pr_3 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x5d5)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_3 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_3).2 = 0x2020220 := by rfl
theorem last_3 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2020220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_3 ok_3
set_option maxRecDepth 65536 in
private def pr_4 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x159408583a10a12026407680a501ea0254079854d08f610a42a5823b0ad6090a2aec015000e004c2008247006a0b940ea85650212042c23c843108661574120856705a20b6412145578002002c00a8007002610241c083c1048e00d417285650212042c2ab81c1058606cc2b8857b08f210c4219855d0a76159c2448243048a0b7c16b457b8002002c0038013000a0044186830f08020f041c3839d001a091c01a82e50aca042c1d0857b045a15840ce81a7057206c411d82c1085206fc120855305a2090c0e685590872110c2ad82df07960ec42098509048a030406580b1017202ec29e854f07e2147a2b0c0010016000c00783c107ca08ac0ca82a9031a08dc0c1857902f205640b7828904fd15ee2bd85608ae3002400a8247006a0b942498571048a0b7c0e6456f8002002c00480150006003c002830f07820f941158247006a0b942b281090ad2055c13e816102d605d40bf818903020a640bb816d02c60a1c13f822d02b209d41148301060a15bc2bc8237054e066c0d281af057e06f42ba857b0aee15842498571048a0b7c0e645778aca042408584310aed15860088387073a00b4123803505ca1594084810b0742158421c83b704860b5c2a982df037e091416081b1056e08ec242855f072e1414060856d0196083c05d854e8abf00441c3837d073a15940818207021e0f2c1ea855f09e515860088387073a159408583a10ac214222bdc4410816090c11d8553056e06fc16081b08ac300040058009002a001c009840907020f04123803505ca026406080ed014a032c07a8091012a02ec07985610a7611ec24a824505be0b5c12184410a9515e6000800b0006003c1b3836906d60db41c083af042e086c1108113022a092c08b837706f60874113824f04de04840a3825b027e049c09b812e8ac30054001800f000e004c00883af07ca00b42b2810b0852102c2a6847d090a153c107856c8aef000400580150006003c003801300221004204838107820e1c1d783e5073a1594084810b074211e42168433048215dc12185610aba14ec20584890a12153404c80a50129157600a8003001e00441c383af07ca0e742b2810b0742024406880a501d2026407285030a9a0e5c24b81030aba081c1e5810e8ac3002400a80070026091c01a82e50ac20664249840f048a08ec16f82b505ae06bc16781bd057d15de000800b0012000c007801105d20c341e0838707ca0e741158247006a0b942b081990aca042c1d0856902ae09f40b0816b02ea05fc0c48441091611242238509048a08ec119809905be0ad405281cd035e024415f8567037a15c4167819b03960a9c16e823705c60cdc19a81e909a515be000800b00120054001800f00220d9c1b4836b06da0e041e08387075e0f941ce82170436088411582470226045412581170aca042c1d0856902ae09f40b0816b02ea05fc0c4844f089a08dc11382a704de066c0a381a5027e06bc09b82bf025e06f4093825b0242093c10e82fb0ae60b8c0e981cd0ae215d416b8243087211042b785090ace026405280908aeb001c0098401038a0b3c0df8241058210a40d882b7047515ce000800505ce0ba40ee81e30972130c19e82ff021a04042b14571800e004c200842b081e090411d82d1056e06fc16081b08adf000400882e705d20c3401585650212042c1d084410ab6083421d8233067e0d2425c84d500de01d4034456d8006003c008838706fa0f941ce856502160e8406080cd019603a405b80b90176035c29e854f080a100c29983f307ea13d22b5c009002a000c00783e5048e00d417281d505b2154c0e3844f038208dc16182a903660ae40ce45698002002c001800f06ce0da41b5836d07020ebc10b821b0442044c08a824b022e046c08f8259024a04b409a813d028a053c1368147044e04fc1b98137043a04bc127812704b604822afc011073a159408583a1012e02f405280cb011202b42af850e8acf00040058015000e004c2048381078215940858479089214ea2b2c1070209158e10381048ac300040058003001e0d9c1b4836b06da0e041e083af07ca085c10d82210456044c08a824b022e046c08f8259024a04b409a813d028a05340aa827b02be05a40b9817d030e06441528189046e05fc1bd8175044e05ac136816104fa055a2afc0010016000c007800500220e041d7838d0a191566004801500220e1c1be839d048e00d417281d5039a0b6416f8243048a10e424a849308fa122c2ac84f30abe043c2b08503072e040c10381048ac30004005800700260044186840907020f040068099018202940658091016202e405d853b088612142ad853d0a9e0f741f8851e8abf0004005800700260044204838107820e1c1ce84830aba14ec22185090182032c05c80bb0a7a0fbc2a7455d8002002c001800f000a00441c08387075e0e7404880d1014a03a404c809b01ba140c2878397071a14322adc011070e0e74284854501da03d407945598002002c0038013002210241c083c1070e0e7404b80d7014a03a404880cd0a76110c28445578012005400380130802091c01a82e503aa073c0e382d3039a090416f849504891556003801307fe1004123803505ca07540e781c9038606ec16281c1047a0b4c21582408aa7002400a800700261004123803505ca075416b82d905be0b4412284950481) (ReplayFast.packedGroup 5 0xcc2b2810902160e842b7823d08de11c4215840f08d6090411d856903360adc0d881b7037a0b3c0e682d705a2090c0df8439037206cc15c819d0ac208b422085090132030406680ed014a032c07480f50106022c04980ad01ae03cc2ad84330a1e0f2c087856302060e5c28983bd07760efc27a84eb07b20f7c2a382150a8515a6000800b0006003c1e083e5045615a40ab827d02c205ac0ba817f0312064c153818b046e06042bc817702b205b40b1827e8ac3000400583c1045615a40ab827d050e15840b6818b030205da2abc0010016002400a8003001e001c009800500220c3c1ff840107820e1c1d783e5073a08ac2aa81b50aca042408583a10ad2055c13e816102d605d40bf81890ade08f4215840f048208ec15d819f089e113419d8237044e0a9c155819b031a0adc0c181b102f206dc0b781bd059e15d41168573048610e422085090132033407680a501d203d4041808b0126035c079855a8ae70004005800700260d9c1b4836b07fe10041b683810782085c10d82210456091c08981150496045c01a82e503aa159408485690ade08f4215840f048208ec16c82d705a2074c0df82e3037206cc15c819d0552062c0c0817702da058c13f815904ea09bc1148147060204fc09b812f024e096c090824f043a0bec2b9455b802a003c003801300220ffc204838706fa0e74019856502160e842b7823d08e210ac235854b0ab608542258543074a0e9c27583df09ea13cc1de83cb0a26043c08185628aeb0004005800700260d9c1b4836b07fe10041b683810782085c10d82210456091c08981150496045c2b281090ad2055c13e856f047a10ac207824104760a1c144816d04fe05dc0ac8275030209bc114818b028e0c04154813f033a04dc15c812f0366049c0dc825b037e0484168824f039a08740e982fb0ae60b8a2b7c009002a000c00780070026001420083af07ca091c01a82e503aa073c2b28109021615bc0c58193033606940d782bf037a15d42ab848d089e113419d8237044e0aa40ce81a703620b040df856b048610e42b8855d0856103c120823b05a60ae40e082c3036515762ae85668ae30004005800506ce0da41b5830f06da0e041e08217043608841158247022604541258117006a0b940ea81cf039215540da8565021215a42218441088a08ec11682bb0572067c0d982ab058606340e082cd0306071c11f8179039a05bc0e9828905c609fc0f1815904ea09bc114814706020cac09f84c3026e0bec097821d024e093c12d81208ad7001c0098401048e00d417281d505b215ac168823b085209022b3c0150006003c003801300220e1c1d783e5073a)) (q (ReplayFast.packedGroup 2 0x914227844d0676155c11b8227086210cc1558573031a090c0c1817902de15d411684410a12026406080cd01da029406580e901ea020c0458093015a035c079850f0796043c2b18103072e144c1de83bb077e13d427583d907be151c10a85428ac3005400780070026004418783ff080210241c3837d073a) (q (ReplayFast.packedGroup 1 0xe740198247006a0b942aa81b50aca042408583a10ade08f42378471092610ac207846b048208ec15d819f0ad2066c15b81b1036e06f4167856105be) (ReplayFast.packedGroup 0 0x2400a8003001e001c009800500220c3c1ff840108120e1c1be83af07ca))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_4 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_4).2 = 0x14000000000000001000002009002048141000090000000040000010002010260 := by rfl
theorem last_4 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x14000000000000001000002009002048141000090000000040000010002010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_4 ok_4
set_option maxRecDepth 65536 in
private def pr_5 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x5d5)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_5 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_5).2 = 0x2020220 := by rfl
theorem last_5 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2020220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_5 ok_5
set_option maxRecDepth 65536 in
private def pr_6 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x1837f001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_6 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_6).2 = 0x8000000000000000000000000000000080000000 := by rfl
theorem last_6 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000000000000000000000000080000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_6 ok_6
set_option maxRecDepth 65536 in
private def pr_7 : ReplayFast.Prog := (q (ReplayFast.packedGroup 5 0x2c0048015000a115422883c1045608bc2a98101020e042415f82c3037a06cc16781a905ae067c2ac818d030605e4147816304fe056413a826f0452089c1a98301060a123c264824503c6076416f455980120054002845508a6154c0808107021215641558229046e0d4c18083050922132412281e303b20b7a2b0c009002a001c009800500220ffc22a8453002e08bc0fa85530202040c0838397073e042408583a10872140c04c80c1014a032c04880a9015e156c207823d058606cc0d4819f0ac20a3c0bc8183031a06542ac82ab033a08a411b81a706a60c0418284910362132412282c103c606fc0ec82d105be07322b0c0010016002400a800f00220ba4187845106da0f0400d800d045607e42a9810702160e840b1828704fe08b40ac843b04de13dc113845b08b2145a2adc0010016002400a800700261024229845107020f04115822f047614ec15d846908ce067c11b8227055609bc0c68159030609fc0bc828f02c515760048015000e004c1ff845308ea10a42158237047608f415482c3033a06cc15c4555801200540098011061e114c00b822f03ea154c0818107072e0e7c08583a10aaa090c21c85030132030407680a5019603d404880b1016e02e405d80f30aba156c23c847b08ea15842a58237033e1104155822d031a0a1c0c18179051d156e0048015000e004c008840108aa00d40f98553020e042c120855b05a611240e7855f05c2121412245578002002c0048015000e004c0028011080211541e08017045608bc01a81f503e6075c0e885530202040c0838397073e042c1d082ff065208a413a827f02c60a3c0bc8183031a15640cf81a90ac206cc120855705aa0704166855505a608fc12181cf088a10e41708505048a026406080ed0916121c05280cb01ea024405880b7017202ec079855f0ab915860048015000e004c1ff8455006a07cc24a84290856091411d823d05c20aec0e781b50392070c162455f8002002c0048015000e004c008830d080211541e0802d001a00d40f98553020e042c1d082410ab60b4c22181cf0a7a0b84122849108fa153c10783f10a3e10f4299455d8aa6041c085855d0ab6110c22485448abb0054009847908f615222adc0010016002400a800700261004204845507020f0401a81f3048214ec1698493039e0b8412245598002002c00480150006003c2298451078208ac11781970556063c11b818507ce05ec113829104de059414082768aab00d40f981d705b615522abc00700260ffc0dd82c3036a08f415d840f047515560048015000e004c2008455006a07cc0e382d305b2090417084950489154e08682070209) (q (ReplayFast.packedGroup 4 0xbdc10f83af07ca089c11b826d02ae09f40b08555051a07040bb81bb030206d40c582a90aba0674120855904760aec15c819f03660aac0dc82c3031a06fc11e818305a2124c0bc81cd048a0a3c16f816303b209fc0f1827504520d4c18082fb098d1566000800b00120054001800f000e004c002801106ce0da41b582e705d20c3c1ff845508a611441b683810782005c016821704360884115822f0226045412581170236047c12c8125025a04d409e814503ea154c0808103020e0e5c1cf810902160e842ab8147027e04dc097812704b60484129824f043a0dc417b821f075e0f94113823704da055c13e81610aaa0a340e081770302062c2ae840f047a0b0c0d981a9033e0aac0c6818302f20a3c0b1828704fe08b413a840b0452141417f835306020bec04c80c109920294065805f012a02ec031854d00a611f424284890972083c2a745578002002c0038013002210041e08017045608bc0fa85530206041c1cb839f02160e840a7815704fa058414681770302062c0c9819b034a06bc2ab8555038206ec0da855d0482156412184390a06026407680a501ea0244079855b0892110c2b085448ab3002400a800700260ffc22a8453006a07cc2ac823d092611a42078245046e08ec17082a905b2067416882b9037e06e40d945598002) (ReplayFast.packedGroup 2 0x2002c00480150006003c0038013000a0d9c1b4836b07fe100422a845308a20db41c083c1042e086c110822b045e044c08a824b022e046c08f8259024a04b409a813d028a154c08081070212155c0a3813f026e04bc093825b0242094c127821d06e2)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_7 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_7).2 = 0x14000000000001001000002001000048181000090000010040000010002000220 := by rfl
theorem last_7 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x14000000000001001000002001000048181000090000010040000010002000220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_7 ok_7
set_option maxRecDepth 65536 in
private def pr_8 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x6740b281d905520a040f1818b0aae060417b817702da058c13f827504520c0426445698002002c001800f000e004c1b5830f08120e041e0802b006608841158553020e042c2ad856302ae09f429d84490ab2151410a844b041a15a40bb816d02c60a1c13f822d02b210f421d826f0ada051c1f2813f0abe04dc12d812f024d15a6000800b001200540038013080211541e0822b006a07cc2a9810106ba156c120818103160aa40ce81a703620b040df82d1039a15a421e843b0ada124412282e105be073c0ec82d303d607c40e082c3036606a40cf82b1055608e40c682a103060a6c11a817904660d6c0b7832309d2059426d834f05020c6c2ab456d801200540088455005a154c083810b0ab6153423e84850a9e083c299456b8002002c00480150006003c002836b08aa0e041108553020e042424883e5048a157c16f825b03b2049c0f1812f026e04fc0a3826f04ee08a41808305099115a6000800b00120054001800f000a0dac187845507020f04110822b0aa6040408381090ab608b414582810ace09142a682df07ca07642af81e304b6049c0978137027e051c137827704520d4c18083050991159e000800b00120054008830d08aa0f040068553020e042c1d0847d090a153c29e83f10a3d1596000800b0012005400780070026001400882e9061e0ffc200840908aa0db41c083c1003600cc006822b006a07e40f985530202041c1ae810902160e842ad82410ac6055c13e845b091e119c22c8245047a14ec1708449039e15642a2851705a6085422584f7038210fc21d82c3045a06cc14381a902da067c0bb82ab030206340c582a103060aa411a8179056205bc11c828906b609fc13a822905fe0d4c1808305099213a402680510085158e000800b00120054001800f06ce0da41b5845106da0e0410b821b0442044c08a824b022e046c08f8259024a04b409a813d028a053c1368147044e04fc1d781370abe04bc093825a8ac300040058009002a000c007800700260dac18783ff080210242288381078200cc110822b0aa60404083835d0216156c120846907ca0f9c11e853b044e0b040d881a7033a06540c6818302f205bc2af825b024e04bc09b813f028e09bc0ac827f02c60a240b6822d02ee06040c582a10326066c15781a5035e0afc0de82cf05ae090c21c84490ab2151410a844b087a13a411a835b0471157e000800b0006003c1b3836906da085c10d8113022a092c08b811b0242094c127821f06e208722aec0010016002400a8003001e001c009836706d20dac18783ff0802114c228836d07020f040188217043608841158113022a092c08b811b023e0964092812d026a04f40a2855b0482084c2ae81b70362157c12182d7059e158411b846907ce08f411382bf04da06bc0ab81a504fa066c0b0819302d6062c0ba818102fe05dc0c4816d03220a1c0cc822d056a102c11d45618002002c0038013000a0d9c1b4836b07fe0db41c083c1042e086c110822b0226045412581170236047c12c8125025a04d409e8145029a055413d815f02d205cc0be81870aa604041ae82a50332068c0d685610476108c207823d057a0b1c11f832d09c11586000800b00120054003801306ce0da41b583ff08a20db41c083c1042e086c110822b0226045412581170236047c12c8125025a04d409e8145056e0ad40cd81af054e0afc0c4823d02fe119c0ba822702d609b40b0827d02ad157e000800b00120054003801300220d9c1b4836b061e1024229836d07020f0400b8217043608841158113022a092c08b811b023e0964092812d026a04f40a2814d02aa09ec0fa85530206041c1cb839f02160e842ad84390882110c281822d0476026414282b7014a05ac0cd809102ea14ec0bf846903120a9c11b455d800e004c00284010aa604041ae855b048206f416482cf05ae090c222823f065a13822adc0010016002400a8007002600141b3836906d60c3c1ff845508a611441b683810782085c10d82210456044c08a824b022e046c08f8259024a04b409a813d028a00d40f985530202041c0848555038611e423d849508ea11cc214842b048a08dc113823b047a0b8413682c502ae06d413e82bb02c2067c0b582ab02ea06340bf8183031205e4153816f0336059415b828103620b040df81c50ab615741218441045a0a1c144816d04fe05dc13a81810452062c17f835306020c1415484c9033a078c15c81d903660b7c16181cd038e07022aec001001600141e0822b0aa60404083810905ae0b6416f81c703b207040f182c303660ae40ce82a9031606040bb816d02c609fc13a822905fe0d4c18083050991156e000800b0006003c002801106da0f0400b822b03ea154c0808103020e0e5c1cf810902160e84282809901da029407a808501e613e41bf855705ee156412182d705b20b7c0e381d90382078c16181b305720674154818b030205dc0b6816304fe09d411482ff06a60c0426445598aa6041c08584390a95155e000800b00120054001800506ce0da41b5845308a20db41c082170436088408981150496045c2a98101020e042410e84b7049e00dc090805104b60134093812f026e04fc0a3826f04ee08a417f835306020c1426445558012005400380130802115401a81f303ae07440e482d5039e090417084950489154e08782070209) (ReplayFast.packedGroup 6 0x6340c1817902de0a2413f827504520bfc2af856e8ab3002400a80070026100422a8453006a07cc2ad8241032a0aac0ce8237034e12440d8824505820b840df82d905a115be00285530202041c084835306020c14264455f800e004c00284010062154c080835d0ab609042b2821300f2078c03d81d900ee075416c82d1059208fc19684e08acb00040058009002a000c007800700260014008836b07fe1004204845508a611441c083c1002e0884115803503ea07cc2a981010206041c1cb839f0212042c1d0855b0482141404c80c1019a03b405280cb01d203d40418085011602440498095014e02a405680af016202dc05c80bb01ae038c0798565046e124423483e507ce091411e853b0abe089c170825b039e049c169812f038204dc161813f0366051c0d4826f033e065c0c7818502f605c40b382830ade1564114835306020c14264804d03c601440ec804305be15840e682d1037d1566000800b000e004c1b3836906d60c3c200836d07020f040158033042e086c110822b0226045412581170aa60404083835d0216156c120827904ee09c4140814902ca0a2c0a0816f045a04e40bc813103060a74094818d054609740ca819d0562069c0d882c1037e0b440e682d905be090c0ec8439089215642a281eb03e20854225820d087a10ec11a823904660d6c19184e909b60d3c18d821f043a0954127456f8002002c0038013000a00441878401078208ac2a981010206041c1cf810b0742156c12082ff065208a413b828102ca0a2c0b7822d02f2060c0c68195033a069c0d882c1037e0b2c168823f05b2109c29f8243087211242a283dd0a791596000800b001200540038013000a0044173830f07fe100422a83c1001a08ac01a81f303ae154c0808103020e0e7c08583a10ab609042b1815704fa05840b5817502fe0624153819b034a06bc2b2824305b60b4c0e081bb036a15bc207823d057e0b0c0de81b3059e06a416b819f055606340c1817902de0594140855705fe0ca4114827504fe058c144816d045a05dc0c0818b055206740d381b1058206fc16582d1047e0b64213853f05c2150420d8245083213b423e850e8aaf00040058009002a001c0098005080211541e0822b006a07cc2a98101020e04242ad82410ac6155c247824505c20b7c16c81d905a2078c0df82c10362069c0ce82a9031606040bb816d02c609fc13a822906a60c0418284c88aaf00040058009002a000c007836b08a20e0411085530202089c2ab83e50ad6157c1a9825b0452049c13b812f04de04dc0a3813e8aaf00040058009002a000c007800500220d9c1b4836b05d60c3c22a836d07020f0400b802d042e086c110822b022607d42a98103020e0e7c084810b0742156c2b1854d09f211f42428489072a0dfc2a7853d0aae083c17b8569045209d413b827f04de0a240a3822d027e101409b856d025e049c12d8121023a0464126824904320fcc1fa84f48ad3000417382e90aa60404083810906a60c0417d84c90972017c03180528adf00040058009002a000c007800700260014008840108121154228836d07020f04011822b006a07cc2a98103020e0e5c1cf81090ab609042b1823b0a760adc15d846f08e2124c234846708d606c40cf856f048a13e411381b705560b841ca837f037a063416c8513059e060c168820105ae05e40df82df02de06e40ec81650366078c14082b90aae067417b82a9031606040bb816d02c609fc13a8229060213222b2c0010016002400a8003001e001c009800500220c3c1ff840108aa11441b683c1002e008c115803503ea07cc2a98103020e0e5c1cf81090216156c120856302ae09f421c8565044e15a411e846f08e2124c234840f08d6091427c823b05c20e541bf81cf0a260b4c10083bb077a0efc0e084eb037606d415d819f055606340c1817902de0594140855705ee15bc2b3822d050e0a240b6827f02ee09d40c0822903160c0415484c9033a078c15c81d903660b7c0dc81cd05a206fa2b3c00100220b9c1758017001a07d42a98103020e0e7c084810b07420f642b385470ab20f7c21984f509da143a2b3c00700261024019855b042a150a2b7c0010016001400883c10456154c0808103073e158c17f83290452150413a823f04fe0b2c0b181b902da06cc0bb82b903020674154818a8ad300040058009002a000c007800700260014008836b061e100422a838107820884115803503e6154c0808103020e0e7c08583a10aaa070c2ad82410ac60b140da81ab03420ab40c7818502f605c42b482ff065208a413a827f02c605b40bb818103160aa40ce81a703620b042b7840f089215142b3849107ca09142af82e104b6073c09382d3025e0b2c09b823f027e109c29f81470a7a09bc1ee8277045a0a2c1404567801200540088455005a154c083810b0ab6153423e84850ace153c21e843b041e14ca2b7c001001600540038013002210241c083c10aa6040c1cf85550ab608ec29d82b908de11c40d9854105860b3411f45698002002c00480150006003c0038013000a0044200845506da0f04011822b006a07cc2a98103020e0e5c1cf81090ab609042b1856908e2124c234840f08d6091427c823b05c20e541bf82bb056e073c289819f03620b4c10082ab058207040c681bf0586060c16881b302f2073415c816f05be)) (q (ReplayFast.packedGroup 4 0x5bc144822c8ac300040058009002a001c009801107fe1004204845508a60e041e08017045600d40fa81f303ae154c0818107072e0e7c08583a10ab609042b1855f047615842b7822904ea09fc0b1816d02ee06040c5819303360adc0d8855d047a14ec1608091037e029416880990a0610e412182db05b20b4c17081c1048a0b0c24881b3046e0ae40ce82a88abb002400a800700260014200845508a600c401a81f30aa604041ae855b04821594109855f0476124c2348245046e0b8415481cf033a0b4c15c81b3037206fc16582d1039a0b6416f824303b211140f7823f065a13822b0c009002a001c009840108aa156c120856500f2078c03d81d900ee07542b08493048a0b7c0e682d10ab91586000800b00120054003801300220ffc200840908aa114c1c083c1002e08ac0fa85530206041c1cb839f02160e842ad82410ac6055c13e816102d605d40bf8189032206642af823b056a06bc11e853b057e02440de80a5059e0264281843904860b6416b82d105be06fc12282c1092206c411b82b703360a9a2afc0010016001c0098005061e0ffc20083c1045600d40f981d70aa604042ad82410ac6055c13e8565081e108c221840b047a090c11682db050e0b4c0b681c102ee0b0c0c081b3031606a40c9819f033606940d782bf0ab2) (ReplayFast.packedGroup 3 0x2002c0048015000e004c002840108aa114c1e0822b006a07cc2a981010ab609042b185650abe08ec2b082ff065208a413a827f02c605b40bb8181031615542498469048a08dc17082a9039e067416982b9036606e40df82cb05a208fc16c844504851556000800b000e004c0028011061e0ffc200840907020f0400b822b006a07d40f981d70aa604040818107072e0e7c08583a10aaa070c2ad82410ac615942af823b0ac20bfc194822904ea09fc0b1816d02ee06040c5819303360adc0d8823d0a760b141608091036a029415d8099033e140c21c824305b61564169818d0596060c11f81790842)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_8 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_8).2 = 0x14000000000001001000002001000048181000090000020040000010002000260 := by rfl
theorem last_8 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x14000000000001001000002001000048181000090000020040000010002000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_8 ok_8
set_option maxRecDepth 65536 in
private def pr_9 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x5b40b1827e8aaf0004005800700260ffc20083c104561564120855d02ae09f40b0816b02ea05fc0c482a703360adc0d881b7037a0b3c16b8557047a0b0c16081b3037e0ae4168819d05b20aa40ea818b03b206040f181770ab605b4114816304fe09d22abc0010016002400a800f000e004c008836706d20dac204845506da0e0400b8025042e086c1108113022a092c08b811b023e0964092812d026a04f40fa85530202040c083835d072e0e7c08583a108de11c4249846908d6091428782df0136076405281e303da020c042808b0ab613e4114839504ee144c13783bb04ce13ac112820306c60c9426e45638002002c0048015001e001c009801106ce0da41b582eb061e0ffc200845508a60db41c083c1002e008c10b821b044208ac089803503ea07cc2a981010206041c1cb839f0212156412080990182033407680a5019603a407a8083010a022c0488095016602e405d80d701de03cc2b1823d08e2124c234840f08d6091411b84f904760b841ca81cf0a260b4c10083bd077e0eec0e084ef09d606ec10c81b504920aec126819f02320aac08e818d0242060c12d8179024e05bc0978165026e0a0409f815b028e09c4137826902b209dc112827f04520c0c1b1832502c60a242ad816d045a01340bb83d900a2060401c82a109820c4c11a45638002002c0048015001e001c009840108aa114c1b683c1045600d40f98553020615540e18559048215740ab827d02c205ac0ba817f03120b140da81ab0342158c2498469081e091411b84f904760b8415383950576066c0cf82b7055606c40c682c1030606fc0bc82d102de07340b282df050207642ab81e30ab608a22b1c0010016002400a800700260044187840908aa114c1c083c1045600d40f98553020e042c1d085590aba14ec20b856303aa0b840ec824503c6124423e84890ab608dc2a78229055a120423f8275031e09fc2b2817902de0a24116840b080614f22b2c00700260044200801b006a07e40f981d70aa6041c08583a10ab209040c1829d031a08cc155819f056606a411c81b3063e0b0c0e082d305b6090c21c84430a7a152c2a28403089614ba2b1c009002a003c003801308021154229801b004e00ac01981f90aa60404081810706ba042c2ac8241039e0b4c0e082c3036606a40cf8197031e06142b1816f02f20a5c0c1818d05460654155819d046e069c231849108be06c412285290a4e0b041048403080e103421b81bf05a2073416c82df0486076421c854b0a8a079c0f882150896083411a852f07f608c4193835709d20e4426745638002002c00480150006003c008830f08aa114c1b6802d0aa6041c08583a10ab2158c11b854d09f211f4244837f0a9e12041078565045a102c201853c8acb00040058009002a000c002836706d20b9c174845308a20f041158553020e04242ae815704fa0a1c144816d04fe05dc13a81810452062c182855b0552013402f82b100a2018c11c803700a60c7425c84b68ac7000400580150006003c1b3836906d60c3c1b683810782085c10d82210456044c08a824b022e046c23183e508be149c201822d051209fc0ac826f028e04fc09b812f024e096c0908253049e087c1b8821c8ac300040058009002a000c0078007002600441ff8401081211542298381078208ac01a81f30aa6040c083839f02160e842ac82410aba055c13e816102d605d40bf818908b6123c23383e708ae091411e823705c20a9c0e7819b05a606940e081af05860afc0d981bd03520b3c0cf82ab031a060c0bc816f0abe026406080a501960244056853b082e143a2afc0010016001c0098011061e10041e08017045607d42a98103020e0e5c1cf810b07421564120855d0a0a140c21c824305ae0b6416f82d103b206fc0f182c10ab606c411482b704ea08ec13f840b051208b22aec0010016002400a8003001e0d9c1b4836b08a20db41c082170436088408981150496045c08d811f04b204940968135027a05140a7826d028e089c09f83af026e04bc093825b0242094c127821f06e208722acc0010016002400a8003001e001c009801106ce0da41b582eb07fe1154229845106da0e041e08217043608841158113022a092c08b811b023e0964092812d026a04f40a2803503e6154c0818555038611e423d849508ea11cc214842b048a08dc113823b047a0b8413682c502ae06d413e82bb02c2067c0b582ab02ea06340bf8183031205e4153816f0336059415b828103620b040df81c50ab20b7c0ec81e30ab608a413b826f028e04fc09b812f024e096c0908253023a093c08c821d049a0dc4124821f04320e541e585568ab700142a98101020e042417f835306020c14264455980220c3c00b81f50aa6040c0838397073e042c1d081cd05ae071c12181c108720b0c28181b301da0ae407a819d01e60aa42a5818b08820604116817702da0a1a2abc001001600441b3836906d60bac187836d07020f0400b821704360884115811303ea154c0818107072e0e7c08583a104ea09dc13f826f02c60a240a3816d045a04fc0bb8137030204bc0c581270552096c0ce8121057204740d98119058609340e08249038e086416c83d5048613cc21c80d70a0603a406645558012005400380130802115401a81f303ae07440e482d5039e090417084950489154e08682070209) (ReplayFast.packedGroup 5 0x10e422184490a2e14f420384f68ad300040058007002600441b3836906d60bac1ff840106da0e041e082170436088411581130ab209042b083cb043209241268119023a048412d8127025e04dc09f81470ac608f4137815904fe058c0b681770302062c154819d034e06c416081bf05a2155c0e64567800e004c0028011061e0ffc2008017006a07d40f981d70aa6040c0838397073e042c1d085550386156412085610826158c11e82c5036a0594145816f045a05e40c1818d0556067c0d482bb036608ec161840b0806070428282d301820b6c06582430172112429e45578002002c0048015000a00441b3836906d60b9c17482eb08aa0db41c08017005a085c10d8221022607d42a98103020e0e5c1cf810902160e842b083cb0762104c10c8249049a04640ad827704e208a40a483050ab6050402f81e30272018c0ec813100a6075416f812905b2091412e82430916048c21c82510a06087406082fb0972032c10780bb0a9d158e000800b00120054003801300220d9c1b4836b05d6100422a845308a20db41c083c1042e086c110822b022600d40f98559048215841e582190492093408c811d0242096c093812f026e04fc0a3849308d2119c2078245046e089c11d82e104de073c0ac82d304fe07040b181bb02da06d40bb82bb0302067c0c582ab055206340ce8183057205e40d9816f037205940df828105a209dc0e6822905be156c0f181d88ac3002400a8007002600441ff840108a6114400b8031006a07d40f981d70aa6040c0838397073e042408583a10ab209042b082270ac61414281821308720ea41db83ab04860b6c16981c1037606d42ab816f02f2060c0c68195033a069c0d88565047a11a4207823704760aac15d819e8acb002400a80070026100422a8453006a07cc2ac824105860b040d981bf03520b440cf82d905560b8411b84910489155e000800b000e004c002836706d20dac18783ff080210241b683810782009410b821b044208ac08981150496045c08d811f04b204940968135027a154c080835d0ab209042ae815704fa059414085570476103c2058423047a08b4143828902da09fc0bb815904ea060413782290316099c17f83530ab6064c112804d00f2078c0cd8363064a014403d81d9034a00e401d803f008601dc0ea81af0982137427482d9057e0c4c10184cb05a20c6416484df047d155e000800b00120054003801307fe100422a8453078208ac01a81f30ab209042ae815704fa05840b5817502fe06240c88199056a06bc2ab8237092211a4122823d05c20afc0de82cf05ae157c16f819b03b2064c0f1818b0ab60604114817704ea)) (q (ReplayFast.packedGroup 4 0xb8413781cf05a6070416181b30352067c0cb818f030a05ec0b8855b02de05e40c1818d032a06740d381b1058215940df824305a210e42218449039a140c2ab80c10502032c14580b9045a100c29e455b8002002c00480150006003c0038013000a00441b3836906d60bac18783ff08021154229845106da0e041e08217043608841158113006a07cc2a9810702160e842ac82410ac20f2c20982190492093408c811d0242096c093812f026e04fc0a38563047a155411b849107ce091411382e104de056413f816302da05dc0c0818b0326066c0d281af057e06f416781650abe0a2414080c1045a09dc065840b080608a405c853d0ab611240f1824303b20b7c16b45558002002c0048015001e001c00983ff0802102422a845107020f04115803503e615540e18559048215740ab827d02c205ac0ba817f0312158c11e82c5036a06ac0d082a7055a066c0c781a5030a06bc0bd82bf02e206f41678567050215a4113848f08b2091417081cf05a6070416181b30352067c155818d030605e40b7855f0132030405280cb012202a405780b90a7615ac12182d905ae0b4416f81bf03b20b040f181b10ab6069c114819d04ea0aa413f818b02c606040bb816c8ad70004005800500220ba41b6801b001a07e42a9810702160e842b083b10826) (q (ReplayFast.packedGroup 3 0x8ac089803503e61564120856107960864124824d02320474090825b024e04bc09b813f028e158c11e8555046e12441f38245044e0b8413781cf02b20b4c13f81c102c60b0c0b681b302ee06040c58193033606940d782bf037a0b3c2a9823b0a760ae4048819d014a065404c818d0abe060c0bc816e8aa700040058009002a000c007800700260014008836706d20dac175830f07fe100422a845308a20db41c083c1002e085c10d82210456044c01a81f503e6154c0818107072e0e7c08583a10ab209042b083cb08260864124824d02320474090825b024e04bc09b813f028e158c11e8555046e12441f38245044e) (ReplayFast.packedGroup 1 0x2002c00480150006003c003801300220d9c1b4836b05d60ffc200840908aa114c228836d07020f0410b821b0442))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_9 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_9).2 = 0x14000000000002001000002001000048181000090000010040000010002000260 := by rfl
theorem last_9 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x14000000000002001000002001000048181000090000010040000010002000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_9 ok_9
set_option maxRecDepth 65536 in
private def pr_10 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x8dc136815704fa05842b0816b031205fc0ba45558002002c00480150006003c008836b061e114c1c083c1002e08140888221045607d4082810902160e842aa855d04b6049c0978137027e051c0a7815704fa05840b5817502fe06242af845b07ce115c11b82a9054e062c0cd8181056e05dc11d816d082e0a1c287822d015a037c20180cb01d203040698509086214f22afc0010016002400a800f000e004c0028011061e0ffc22984510782005c1028111045607d4082810902160e84113827104de09a40ac827704fe08a40b1828906020c140b6822d02ee0a540c0829b0316064c154819b055e08dc0d282b708c611a422f81af047608f420b8403057e06f416782d705be07640f181eb0abe10c421a85090466030406580b30a560fe41eb823904620c7c18e832306b2136a2afc001001600140088381002e081408881f5020a042408583a10abe14f41db83ab013e02e40698225014a032c07483550112030406f84c90a0a143c1c483970a191556000800b00120054001800f00220d9c1b4836b061e114c228836d07020f0400b82050222085c10d82210456044c08a824b022e046c08f8259024a04b409a813d028a07d4082810902160e841d783e50aaa089c11b809504da0aa405281570316026404f827d030214240b08177086205ac0b68175050e05fc1168189054e066c15b823b082e100c29e45678002002c0048015000e004c002836706d20dac175830f07fe114c228836d07020f0400b8023040a044410b821b044208ac08981150496045c08d811f04b204940968135027a05140fa8105021206dc16081bd047a0b3c238846908ce103c23582d7046e089c11d82df04da0ae40ec8157033a078c13e82a9031606040bb816d02c60a1c13f822d02b209d41378229028e0c04182813f026e0984097812704b604842ae811d049e046410e824d05f6092426184c704320bfc100837d07aa088c28884f30116029404b455f8002002c00480150006003c1b3836906d6114c228836d07020f0410b821b044208ac08981150496045c08d811f04b204940968135027a05140d3819d032a06340c1817902de157c2b1827f02b215940a3813f026e04bc093825b0aba0ebc1f28227046e09b40ab827d02c215840b5818902fe05d22b2c0010016002400a8003001e114c22883c10456053c1378157044e09f41f38161046e05ac2b08175031205fa2b1c30f02c60a240b6822d02ee102c0c0823b03160adc0cd81928ac30c3c15482a70316066c0c082b702ee08ec0b6840b050e08b22afc0010016002400a800f000e004c008836b08120e041e08017040a044411081f5020a042c1d085090132030405280cb010a024404a80ad017215542ae825b024e04bc09b813f028e157c22d846708ae14ec20b850e8abf00040058009002a003c003801300220c3c204845106da0e041e08205022208ac082810b0742089c27c826f08d2056429d827f082e14f4144840304591576000800b0006003c1b3836906da085c10d8113022a092c08b811b0242094c127821f06e208722aac0010016002400a8003001e001c009836706d20dac229845106da0e041e08217043608841158113022a092c08b811b023e0964092812d026a04f40a283af07ca089c2a6823704da103c0ab823b04fa0adc0b0819b02d60a9c0ba818902fd156e000800b00120054001800f000e004c002801106ce0da41b582eb061e0ffc229845106da0e041e08017004608140888217043608841158113022a092c08b811b023e0964092812d026a04f40a281f5020a04240858553036a11e423d847508e610a42158477046e089c11d823d04da0aec0ab819f04fa0aac0b0818d02d6060c0ba817902fe05bc0c48165054e0a040cd815b056e09c40d88149058205040df8139038a04c4094825d0246156c0e381c1058606cc15c819d0552062c0c0817702da058c143827f045a056413a826f0452051c1338301060a04fc09b8261025e049c12d812104a604741278119043a09341b882fb0492087c10c839d06fa0f542798097014a023c2aa824305ae0b7c0ec81e30986131c17f83550402088c1128397075614722aac205022204140858439088215622adc0010016003c002801106ce0da41b582eb06da0e0400b82050222085c10d8221022607d4082810902160e840e682d905be090c0ec843903c607bc2ad854b0ab20284079839d07320e7c05280f504320214076824909f2141c1268555074e046410e811d05ee048412d8127025e04dc131813f0446051c134826f044a09dc1a882f5099208a22adc30f0882155c11682cd050e0b0c0b681b302ee0ae40c0819d0552062a2acc011002e081408881f5020a042c1d0854b0a1203cc07a80ec8aaf00040058005061e0f04018822b04261104222822d047e0a241b0832d04fe138413a832b04511556000800b00220d9c1b4836b05d60c3c1b683810782005c10b821b044208ac08981150496045c0fa824f04a2048408c825b049a049c124812f043204dc1ce837d027e051c137815904fe0a2411683d5088213cc2a580d701d203522a9c009002a001c00983ff0802115401a81f3037607042a98241092a10ac122823d05c20b140e781c90385154e0048015000e004c1ff8455006a07cc0eb81d105a60b540e781c305c20b1412284930479) (ReplayFast.packedGroup 6 0xb0c0c681c1059a060c1698179039e0b6c0b781d5048605940ec843909160a040f181ef02b6155c13881490282159c12d8127025e04dc131813f028e09bc0ac827704fe08a41448301060a157c11685090aca026429d80a50121159e000800b00120054008836706d20bac22a836d002e081408882170436044c0fa810502160e842ad848308fa04842ae811d023209341248219073a0df428480c1019a032c07480bb01ae153c1f684f28ab700040058009002a000c007800700260d9c1b4836b061e100422a845308a20db41c083c1040a044410b821b044208ac08981150496045c08d811f04b204940968135027a051401a810503e6042c2a981b5048a0b840e781c90ab6090416981c10ace090c21c8561044e09b40ab827d0ac61104221822d04760a1c15d816d033e05dc0c0818b0aaa06340c1817902de0a2413f815904de051c09f8137025e049c12d855d07ca08dc154819d057206cc0dc81bf05960b442ab81cd03de076416f455580120054003801307fe114c0ca82ab033a08dc15c846903660b0c11e45638002002c00480150006003c0038013000a00441b5830f07fe10241c083c1002e08140888221045607d4082810902160e842b1846308ca11a41f2823d0aba0b0c12d81b3024e06a4097819f026e065c09f818f028e0614137817b02b205c413f816302da05dc0c0818b0326066c2aa819d032a06340c1817902de05941448281045a056c13b856504e208a411d853b02920c0418282b7012205040d880a504c60b0404c81bf0a120b442af81cd03c6076416f45558002002c0028011061e0f0400b801b003a0814015802f022208ac0fa81f9020a042408583a10572155411d81bf0596105c224856505a208b40e6828b05be0a040ec815b04ee078c138822902920c04182814104c6157c28485590182033407680cb01d203d405c80e101c603bc079853d0a8a101c1e9844b041a14bc108853703f6130c195853f047d158e000800b00120054003801300220d9c1b4836b05d60c3c1ff845306da0e041e08217043608841158113046e158c1ce82190492093408c811d0242096c093812f026e04fc0a3826f02b209fc0b1816d02ee06040c582a9033a15a411d840f0aca08f411682c3051206cc0b781a902f2067c0c182ab031915a6000800b000a0f041028111045604140848553036a0aec15c819f03660aac0dc818d037e060c1688179039a05bc16f816503b20a040f1815b04ee09c4114814906020c142af814104c5158e000800b002a003c003801300220d9c1b4836b05d60c3c204836d07020f0400b8021040a00cc088821704360884115811303ea0414084810b0742154c0da85090132030406680ed014a032c07480f5010602140478093012a02b405980b701ae03cc27c854d08de103c236846b0476143c15d83b50866067c2ac854505560854225818d0a86060c0ff83a7074a05e428c816f077a0ee427784eb043209241268119023a048412d8127025e04dc09f81470ac609bc158815904fe058c144816d045a05dc21e843b07be0f6c14d8239046614ac19185348ac300040058009002a000c007800700260014008836b061e0ffc22983810782005c1028111044208ac0fa81050212042c1d0845b08ce0f9c1d78457047a08dc2ae82c304b606cc09381a9025e067c09b82ab027e06340a38183029e05e40ab816f04fa05840b5817502fe0624153819b0ac205b40bb818103160aa40ce82b90aaa08ec0df8443082e0b442b281cd045a0b7c14481d904fe078c0ac827502a208a40a48301060a0504131855f0a1e142405680cb0181157e002801107320e7c264835304451586000800b000e004c0028011061e10241c083c1002e0814088822b03ea0414084810b0742058c143827f045a056413a844102a208a40a48301060a05041318565047614ec15b8091036202941608099037e141c28482d1072e0e640e6822305be0d4c0ec81e30991159600380130022102400b8205006604440fa810502160e8420b8449080614f404f80b9014a032c04980c10192141c2a58545074e085422585428acf00040058009002a000c007800700260014008836706d20dac17583ff08a611441b68381078208140888217043608841158113020a042416c82d1037e06e40d98567073a0e641cf82190492093408c811d0242096c093812f026e04fc0a3814f02ae09f40b0816b02ea05fc0c48555033a06540c6818302f205bc0b2828102b6158c11e8565044e0f9c11b82a9054e062c0cd8181034a05dc0d7816d057e058c0de827f059e056413a82d702a208a416f814906020c140ec814103c6098c264835304451596000800b00120054001800f06d6114c1c083c1044208ac137827102b2052413f814102c604e40b6813102ee04a40c0825d0316048c12a82a904a208dc10e83e506e2087a2b1c0010016002400a845308a20f04115846908ce08dc11382a904de062c0ac818104fe05dc0b681628aab001c00983ff034e0ae40d8823b0582103c11e45678002002c00480150006003c1b3836906d6114c228836d07020f0410b821b044208ac08981150496045c08d811f04b204940968135027a05142b381b1034e06740ca818d030605e40b781650502056c2aa856304fe05642b28147027e04dc097812704b615741d783e5044e)) (q (ReplayFast.packedGroup 5 0x44410b821b044208ac08981150496045c08d811f04b204940968135027a05140fa81050216156c24a84930922123c11b822704da055c13e8557033a0aa40c5818102ee05b40b1828704fe08b40ac826f028e04fc09b812f024e096c090855d023a0464126824904320e741be83d509e6025c05e80a50196024429d84890816159a2abc0010016002400a8007002600141b3836906d60c3c1ff840108a611441b68381078208140188111042e086c110822b0226045412581170236047c12c8125025a04d409e8145006a04140f9810b03ae156c24a84930922123c120823d046e089c13681a703620b040df82d10aae08ec24485610426110c211840b048608b416d82d905a607540e082cb03b20b0c11f81ef03660d8419681a909c2067c19582ab0452063413a818304fe05e40b782888ac300040058009002a00441b3836906d60bac187845508a20db41c083c1002e006c102802b0222085c10d82210456044c0fa81f9020a042c1d0855b091e120c23e82270ace032c06080c3018a15841ce82190492093408c811d0242096c093812f026e04fc0a3826f02b209fc2a9822d0806159429e83c707b2034c28380e90872039c2a7848108fe0fb4291820d0a61154e000800b001200540038013000a0ffc200845308a20f041028111045604140848553036a06ac0d0855b092a124c248848f048208f411b8227055a063c0c2817b02e20a2c144828102de056c13b817904e208a40c1814906020c140c681410556098c0cf855f0352078c0d981d9058607540e081cf05a51586000800b001200540038013000a00441b3836906d60c3c1ff840108a611441b683810782005c00f82050222085c10d82210456044c08a824b022e046c08f8259024a04b409a813d028a00d40fa810503e6042408581d70742156c24a84930922123c120823d046e089c13685090a0a10e41d483ab03fa0f1c12182db05b20b4c0ea81c103b20b0c0f081e3036606a40cf82ab031a060c0bc816f0aca08b4144827f02b209d4137822904ce0c14112836306aa130417684c68acb002400a8011061e115400b8205022207d4082810b0742156c241847d0806148429e83ed01a6153c07480e68acf002400a801108aa0814088810502160e842ad848308fa02e405d853d07d6153a2abc0010016002400a800700260014008836706d20dac18783ff08021024229845106da0e041e08017040a044410b821b044208ac08981150496045c08d811f04b204940968135027a051401a81f5020a07cc084810b03ae0e840e88553036a156c24a84930922123c120823d046e089c16a826d05760ae40cf81b30556) (ReplayFast.packedGroup 1 0x40058009002a001c009801106ce0da41b582eb061e1024229845106da0e041e08017040a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_10 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_10).2 = 0x14000000000002001000002001000148181000090000020040000010002000260 := by rfl
theorem last_10 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x14000000000002001000002001000148181000090000020040000010002000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_10 ok_10
set_option maxRecDepth 65536 in
private def pr_11 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x5ce)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_11 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_11).2 = 0x2220 := by rfl
theorem last_11 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_11 ok_11
set_option maxRecDepth 65536 in
private def pr_12 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0xfa400b801b003a0094102802b005e04440fa81f9020a04240858555047a15742b0824305b20b440df82c10362069c0ce855f045a148429183cf07b2080c1e3820d0a0a030406680ed019603a407a80b901c203bc29e842d085e10d429882110ac6156415481fb046e119429b45638002002c0048015000e004c002801106ce0da41b582e905d61004228836d07020f041e582050222085c10c821b044208ac0898249049a046408e812104b6049c0978137027e051c0a7815704fa05840b5817502fe041408482ef03160a7c0c0823502ee0a4c1b2816d0462058c1ab835f04fe135c13a803d00c201ac114805100c601d418083050096015c03984bf09d20d5425e455f8002002c008836706d20dac175836d07020f041e582170432086c110822b022609241268119023a048412d8127025e04dc09f8147029e055c13e82870abe05b40c5818102ed1586002801107360e2c20983cd002e081408881f5020a042c21c84490a1214f406080cb0171157e000800b00120054001800f00220d9c1b4836b05d6114c228836d07020f041e582170432086c110822b022609241268119023a048412d8127025e04dc09f8147032a0aa40c6823703060f9c0bc822702de09bc144827f02b1156e000800b00120054007800700260014008836706d20dac175830f07fe1024228836d07020f041e5839b0716104c1e68017003200841028111042e086410d82210456044c124824d02320474090825b024e04bc09b813f028e07d408281090216155411e82ed062a07dc2ad855f03fe0eac281809901820294065808f012202e429d85530a7a10bc22485190486117416c822705a209bc0df8159058209fc0d88163034e05b40ce8177032a06040c6818b030615640bc822d02de0a222a9c0010016002400a8003001e001c009801106ce0da41b582eb061e0ffc229845106da0e041e083cb042e086410d82210456044c124824d02320474090825b024e04bc09b813f028e053c0ab827d0aaa08f42058443045a090c14382d902da0b440bb81bf03020b040c581b1034e06740ca82a9031a08dc0c183e702f2089c0b7826f051209fc0ac455f8002002c0038013061e0ffc1e0822b0aaa08f42af815904fe058c2a9816d045a05dc0c0818b0326066c2ac840b088208ec12182b705b206c416881bf05811566000800b00120054001800f000e004c0028011061e0ffc204845307020f041e5839b0716104c1e883cd07d2005c00d8205005e04440fa81f9020a042c2aa823d0a0a026406080cd01da03ec05280cb01d203d407f80910172036c07080ef01f214ec29e85210a46112421a83d9048614c416c821105a206fc16081b1034e0674154823708ca0f9427e85368ab70004005830f07820f441e68017045607d41d383c70ab6157c0ac827f0aa608b4205855d0a41154e000800b0012005422983c10456154c0c7818502f605c4144828b02de0a040bc815b030615640c682ab046d157e000800b00120054001800f00220d9c1b4836b05d611441b683810796085c10c821b0442044c124824d02320474090825b024e04bc09b813f028e0544137814904d2089c0a08225075e04e41788131043e04a412e82548abb0014008839b0716104c1e68017040a04440fa81050212042c06180f9019603fc05c80fb0a7a10c4284455b8002002c0048015000e004c008836706d20dac175830f0812114c1b6838107820f2c1e883cd002e085c10c821b044208ac0898249049a046408e812104b6049c0978137027e051c0a7815704fa07d42aa823b0a760ae4048819d014a065404e818d030605e40b781650502056c2ac82370552155c0c58521030208b40bb816d050d1566000800b00120054001800f00220d9c1b4836b05d611441b683810796085c10c821b0442044c124824d02320474090825b024e04bc09b813f07ca0f9c1138271029209a40a0822502720bc4098821f0252097412a45578002002c003801300220d9c1b4836b05d60c3c1ff836d07020f041e582170432086c110822b022609241268119023a048412d8127025e04dc09f8147029e055c13e816102d605d40bf81890aaa08f415382a90336062c15b8181036205dc160816d037e0a1c168822d05b2110412145558002002c0048015000e004c002801106ce0da41b582e905d60c3c200845508a611441b6838107820f2c1cd838b07a20f3400b82050222085c10c821b044208ac0898249049a046408e812104b6049c0978137027e051c01a81f5020a07cc084810b092611a4233842b081e091411b8227048208ec170826f039e0564169827f0382058c0dd816d036a05dc15d8181033e062c15582a9031a0674158818305360ae40bc81b302de06e40b28289037e0a0411682d102b609dc0e682d904e208a416f824302920c140ec8439088205040ee8509027203ec09880ff025203e412e8523024610f421d8251047208cc10e831d064612e22a9c009002a001c00983ff0802115401a81f3032e067c0d481b30aa608f4249842b081e0914120823b05c20aec0e781b505a607040dd45538012005400380130802115401a81f3058607042a98241092a10a4122823b05c20aec0e781b50392070c16245538012005422a8453006a07cc0eb81d105aa0b4c0e181cf058a0b840da8245035612440d082ad046d) (q (ReplayFast.packedGroup 5 0x11441b6838107820f2c1cd838b002e081408882170432086c110822b022609241268119023a048412d8127025e04dc09f8147006a07d408281f30216155411e85530392070c16281b50abe090423c847b092a11d423984290ac2091411b8227047606cc170826f05760b0c0ac819f038209fc15581c7031a0b640c1824302f210e40b78289045a1104284854b01da03d4079455f800e004c1ff8555047a154c2af82d30366070416145538002002c0048015000e004c0028011081211541c083c107360e2c1d8841307d2005c1028111006a07d408281f30216075c2aa81cf05b60b8412182450872122c24a854f014602ec05280cb0122030429d84430a11157e0048015000a004422a838b0762104c1e683e9040a044401a810503e6042c0d4819f0ac2157c2a9855b05c20914244853d0a9e034c07480e68aa700040058009002a00441b3836906d60bac187845508a611441b6838107820f2c10b82190436088411581130492093408c811d0242096c093812f026e04fc0a3803503e6154c20582e1045a0914248848f046e089c155826f031a05640c1827f02f205bc144455f8002002c0048015000e004c187840908aa0e041e0803503e6155411d853b057202440ce80a50abe026404e822d0aba158c12282e10aad158e000800b00120054008836706d20dac175845308a20db41c083c10796085c10c821b044208ac0898249049a046408e812104b6049c0978137027e051c248848f046e089c154826f031605640c0827f02ee05b40b1455d80160014008830f07360e2c1e883cd002e07d428283c70a41158600380130852158411d82b90339156e2ad855c8ac300040058009002a00441b3836906d60bac229845106da0e041e083cb042e086410d82210456044c124824d02320474090825b024e04bc09b813f028e11d42398237044e0aa4137818b02b2060413f817702da058a2abc0010016002400a8003001e001c009800500220d9c1b4836b05d60c3c1ff845308a20db41c083c1079600c410b82190436088411581130492093408c811d0242096c093812f026e04fc0a3814f02ae09f40b0816b02ea05fc0c481910332155411e82130aa608ec15a82b9035e067415f81950abe155c0de818d045a08dc1678183084211041f381790486089c0b782d905ae09bc0b282d105be0a0416481d904ee08fc0f7822906c20cb419584e08abb0004005800700260014008830f08120e041e0839b07160f441e6801703ea15542ae823b0a760ae4048819d014a157c04c809d045a14141e385208abb002c0048015001e001c009800500220c3c1ff845307360e2c20983d1079a) (ReplayFast.packedGroup 1 0x2002c0048015000e004c002801106ce0da41b582eb061e0ffc200845508a6)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_12 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_12).2 = 0x14000000000002001000002001000248181000090000020040000010002001220 := by rfl
theorem last_12 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x14000000000002001000002001000248181000090000020040000010002001220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_12 ok_12
set_option maxRecDepth 65536 in
private def pr_13 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x5ce)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_13 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_13).2 = 0x2220 := by rfl
theorem last_13 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_13 ok_13
set_option maxRecDepth 65536 in
private def pr_14 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x154c0c7818502f605c414582810aaa042c1d0855b040e043c1b882fb045209dc13a826f04fe051c144813f02de04dc0bc812f0306049c0c6825b05560484129819f023a087c0d482bb023206cc11d824d058609240e0821905a60e741e5837d05b613bc12180d70872110c07480cd0a11156e000800b00120054001800f000e004c002801106ce0da41b582eb07fe10041b68381078212ac25484a7094a005c00e821704360884115822d047a090408981150496045c08d811f04b204940968135027a051401a81f503e6075c0e882d503860b140da8553031e06140bd817105160a042aa810902160e840808103072e0e7c2ad81fb05e61574227844d067608dc113826d0abe0dc417d822904ee09d4137827f028e0a2409f816f026e05e40978183024e063412d82ab0242094c0cf811d043e06a415d811909320e540d9823b049a0b0c12481c104320b4c16d82430872112422185030132033407680a501d203d404580d701e613bc2a5838f0962144a2afc001001600240018007002600141b3836906d60b9c174840106da0e041e0821704360884115822d0226045412581170aa6063c0c2817b02e20a2c14085550212042c177821d049e048412d8127025e04dc09f814704de09dc11482ff05fa12dc01b806d00a201d4024804b009a019c2648393061612ec1a684bf074612f22aec0010016002400a8003001e001c009800500220d9c1b4836b07fe10041b68381078212cc25584a9094a005c10b821b044208ac116823d0482044c08a824b022e00d40fa81f30aa6063c0c2817b02e20a2c140815b0aaa042408583a1048a0b840e782d303820b0c0d981a9033e15741bb837906f6155c10e822702b209dc127827104fe08a4090814905120c1417f825b028205bc093813902f204bc0988183026e04a40c6813f04ba06541348255033a087c0d3849903620b040df82d1039a0b6416f824303b210e40f185030992026418580a5044a023c24f83a50a351576000800b00120054001800700260d9c1b4836b07fe10041b683810782129c252821704360884115822d0226045412581170236047c12c8125025a04d409e8145046e0aac0c6818302f205bc144827f0ab2089c272826d00fe09d4040822900fa0bf417d84b68ab300040058009002a000c0078007002600141b3836906d60ffc200836d07020f0425584a9042e086c110822b045a08f41208113022a092c08b833106660dcc10e824f0242096c093812f026e04fc0a3814f02ae09d413e8229050e0bfc264816d03c605dc0ec818105be062c0e682a905a206740df81a7058206c22adc5550212156c11483010ab1156e000800b00120054001800f000e004c1b3836906d60ffc200836d07020f0425984ab0952129c252821704360884115822d047a090408981150496045c01a81f30aa6063c0c2817b02e20a2c14082770aae08dc2ad8227089a0dcc122821d05c2093c0e7812105a6096c0e08127058604bc0d98137035204fc0cf81470556053c0c68275030609fc0bc816f0511156e000800b00120054001800f000e004c002801106ce0da41b582e705d20bac1ff840106da0e041e084b3095612a400b821704360884115822d047a090408981150496045c08d811f04b204940968135027a051401a81f503e6075c0e882d503860b140da81ab0aa6063c0c2817b0aaa042408583a104da09bc13a814704fe04fc144813702de0a440978179024e060c12d818d0242094c155811d049e067c1598119043a06a4126837105ee06cc124821f058608641ca81c105a6073c16d81d505c2090c0ec82450872077428184b9019a0d0419e80e9047208bc06b83f7079613ca2acc0010016002400a8003001e001c009800500220d9c1b482e705d20ffc200840906da0e041e084ab0952129c25280170032006c012802b006607d40fc85550212042c17783a1060a0bfc261804d00be01c40f1805100c601d40ec8037007a0104029805500b2017403281d50ab2090c21c85030132030407680a5019603d404180850116023404880a9015e03cc27c853b06fe12641ca84430892152c2a284a1093e12c410a820d0a2612d41d9838d03ee12ec27582030ab6157427284b7069612e22aec0010016002400183c1045608b42a98339066a155c26c8159046a09fc1518289030605e40b7455b8002002c00480150006001c009800500220ba4200836d070212ac252801b005200340fc85550212042c17783a1089a0cbc25f851509c6145c10584f68ab300040058009002a001c009836706d20dac1ff840106da0e041e084b3095612a425384a5042e086c110822b045a08f41208113022a092c08b811b023e0964092812d026a04f40a2814d02aa09ec142816b02ea05fc0c482d905a206fc16081b1034e06740ca818d030605e40b7828904fe05642ab8237054e0aa40cd818b034a06040d78177057e05b40de8287059e09f416b815705be09b4122844d044d155e000800b00120054001800f06ce0da41b5836d0702129410b821b0442044c08a824b022e0ddc1bd821d044e093c1378121028e096c09f8127026e04ba2aac1070209154e0048015000e004c1ff8401096612ac25484a7047a090401a81f303ae074416a81c3058a06d40d581a1032e0ab40cf82370352113c0d9824505860b840e081cf05a5) (ReplayFast.packedGroup 5 0x8b411e8241022604541258117006a07d40f981d703a20b540e182c5036a154c0c7818502f605c414582810aaa042408583a10ab6081c08782a9033a069c0d882c1037e0b442b0821d049e0944090811904b609340938249025e086409b8263073a04fc0a3826f02b209dc13f822905120c04182816f02f2060c0c682ab033e06a415d81b304760b0c20b81c1059a0b4c0e782db03aa090c0ec84390886078c28484c3019a0cac17f80e9047e088c071849d0a811586000800b00120054001800f000e004c002801106ce0da41b582eb07fe10041b68381078212ac2548017042e086c110822b045a08f41208113022a092c08b811b03ea1554084810b0742156c103810d021e0dc417b8561039e0b641698243038210e416181b303520ae40cf823b0556105c2248443031a060c0bc816f051209fc0ac826f028e04fc09b812f024e096c0908253023a087c08c824d049208641ce83cb06fa142406080cd019603a405c80d70a7a0f4c27945618002002400a82e705d212cc01a81f30aaa156c103810d03aa0b840ec824503ba0cf425c455f80120054001800f000e004c1ff8401096612ac25484a7003a08f4120803503e607ec18b855f048a0b840e782d303820b0c0d981a9033e158410e83770aba08da2b0c0010016002400a8003000e004c008836706d20dac174830d05d60ffc200836d07020f0425584a9094e005c10b821b044208ac116823d0482044c08a824b022e07d42a9818f030a05ec0b8828b050215542ad8207021e093c128812104aa046412d824d024e09240978219026e0e741e5813f028e09bc0ac827704fe08a4144831d05fa05bc10f817906fa060c14e84ef031a03ac0ca82ab01ea0674158823701e2069c11c8337066a06c424d83f7058214dc0df83fd05a208cc0e684d105be07a40ec455f8002002c00480150006001c009800500220d9c1b4836b05d60ffc200836d07020f0425984ab0952129c2528017005a085c10d8221045608b411e8241022604541258117006a07d40f981d703a20b540e182c5036a06ac2a9818f030a05ec0b8828b05021554084855b040e0434087844f06760d1411b855d043a093c12881210232096c1268127049204bc10c8137073a0f2c09f814704de056413b827f04520a2418e82fd02de12dc2a88179006e0df40c1829d00a213bc0c6804f01d60aac07a82b301e208e424d83f70a6e083c1fe84e7069208ca2aec0010016002400a8003001e001c009801106ce0da41b582eb07fe10041b68381078212ac2548017042e086c110822b045a08f41208113022a092c08b811b006a07d40f981d703a20b540e182c5036a)) (q (ReplayFast.packedGroup 4 0x11341b98375046e091410e82e1049e073c09082d304b6070409382c3025e06cc09b81a9027e067c0a382ab029e06340ab818304fa05e4143816f02da0a240bb827f0302056413a818b02a208a41548149060206740a08559034e04e41318223036204c41cb839f058204a40df825d05a2048c12a81cd05b2094410f82df048604641ca81d9087209340f185030492131c066821903f603a41e580d709dd154e000800b00120054001800f000e004c002801106ce0da41b582eb07fe10041b68381078212cc25584a9094e129400b821704360884115822d047a090408981150496045c08d811f04b204940968135027a051401a81f503e6154c0c7818502f605c4145828102b61554084810b0742156c103810f044e09b41388157029209f40a08287027205b409881770252060412e818b0246157c2b08237089e0ddc2ab8245043a056413b82e1049e094413f8229039e048408c828906020c14169825b049a05bc0e08127049205e4161812f0432060c0d98263073a06340ca819d034e0ae40d8823b0582105c0df82cb05a2073416c82df0486076421c844303c6142426180cd06560bfc074823f0446038c24e85408ac300040058009002a001c009800500220d9c1b4836b05d60ffc200836d07020f0425584a9002e085c10d82210456) (ReplayFast.packedGroup 2 0x2002c00480150006003c003801300220d9c1b4836b05d60ffc200836d07020f0425984ab0952129c00b801d042e086c110822b045a08f41208113022a092c08b803503ea07cc2aa810902160e842ad8207021e154c1bd83310666)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_14 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_14).2 = 0x18000000000000101000002001000048141000090000001040000010002000260 := by rfl
theorem last_14 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x18000000000000101000002001000048141000090000001040000010002000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_14 ok_14
set_option maxRecDepth 65536 in
private def pr_15 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x61d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_15 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_15).2 = 0x2000000000002000220 := by rfl
theorem last_15 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000002000220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_15 ok_15
set_option maxRecDepth 65536 in
private def pr_16 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x81c2868521021a0f44287455b8002002c0048015000e004c1ff8401078212cc25584a9094e1294115823d048200d40f98553033a069c0d882c1037e0b4416c82e1048a113c2268237044e0aac137818d04ee060c140817902de05922b7c0010016002400a800700260ffc20083c1096612ac254822b047a090401a81f30ade06542ab818d048a060c17082df02f20b640ec816f05a2078c0b281bf05020b040ad81b1034e156a2b7c00b00120054003801307fe10041e484ab09520074011823d0482067415881a703620b040df82d105b207540ec81e3098613240fd831d040208e41fc849b0a420f0c1e284fa8ad700040058009002a001c009801106ce0da41b582eb07fe10041b6838107820f2425984ab0952129c252801d042e086c110822b047a0904089803503e61564084810b074215ac0ce82b1034e06c416081bf05960b4416c81d505c2076412281e3089e113411b8227055609bc0c6818302f205bc0b2828102b609dc138822902920c040a08139026204a412e81230ade130c0fd831d05fa0bec11c821d0aa20fe41288119049a092410c83cb073a0df4278850901ae03a4066456f800a00441e4855902160e841cc832b0a1208fc066841d01d2038c29f456b8002002c0048015000e004c002801107fe10041e083c9096612ac254822b047a090401a81f30ab2042408583a1032a154c2ab818d045209140c1830105c20b7c0bc82d903b205bc16881e302ca06fc16482810582056c0d881a70ab60e641958509047e033420e80e901c614fa2aac009002a001c00983ff080212cc25584a9047a090401a81f3056e0ae40d8819d0582155c0df824505a20b8416c45658002002c0048015000e004c002801107fe10041e083c9096612ac254801d045608f4120803503e6156408583a1087215940fd82f30ace14242838399082a0f1c1c183850ad208ec2aa81950aa6155c0c68229048a060c17082df02f2073c0ec816f05a6078c0b281c105020b0c0ad81b30572156a2aac19d0aaa15ac2b682288ad300040058009002a000c007801106da129c252855902160e8420184490a7a027c05c80a50196021406484f90a960dfc25685688adb00040058009002a001c00983ff08020f0425984ab0952129c252822b047a090401a81f303ae074416a81c3058a06d415d82b9033e06cc16181c105a6073c1708245089e113411b8227055609bc0c6827703060a040bc816f02c915ae000800b00120054003801307fe1004204838107820f2425584a9004608f4120803503e6075c0e882d503860b140da84c9063a0bf41008569047614ec15d80910562029411c809d07f210f429245698002002c0048015001e00441b684a7094a156408583a10806112429e809f017202940658085010e032427c854b095e13ea2b3c0010016002400a8007002600442048381078212ac254855902160e8404c80c1014a032c04880b90a76105c20184490a791596000800b001200540038013000a00441ff840108120e041e083c9096612ac25484a7094a08ac11e8241006a07cc0eb81d105aa070c16281b50ab2042408583a10ac608ec29d82bb0122067c05280990a120e642b0819d0aaa0ae40d982c303820b4c0e782e1048a113c2268237044e0aac137818d030605e40b78165050209dc11483010985158e000800b00120054001800f00220db41e484a7094a006c0fc855902160e8420b8403089214f404f80b9014a032c0428087017e030406484f90a12141c2a5854506fe0e741c18385095e12b421e84ff09f51556000800b00120054003801300220ba418683ff08020f0425984ab0952129c252802b045608f412085590212042c1d0805f03c6018c0ec805b03aa0b7c0e7824505a6113c22681c1046e089c161826f036605640d4855504fe067c158843d041a10ec0b182ab047205b40c68177053608cc1a1834909a9158600480150966156408485530aae08a4122830105be130c0f181d88abf00040058009002a000c0078007002600441ff840106da0f2425584a9094e129400d801d047a09040fc855902160e840e682d705a2090c0df8439058206c415b823b082e100c224853d013e02e405280cb010a021c05f80c1019213e428485070a9615141bf839d07060e1425784ad087a13ec0fd84fe8abb00040058009002a000c00783c1094e12941158193054e062c11b818106f605dc113816d04de058c13f81588ab700040058009002a000c008836706d20dac175836d07020f041e484a5003a008c10b821b044208ac08981150496045c2ac810b0742130c264831d03f60bf417d820106660874113824f04de09c40ac814904fe05040b1813902da04c40bb8129030209740c5812304aa064c128821f055e046411c824d07f2126c124821907960e741be84f3012e035c05280e9010e033427d83850a09156608381048aaf00040058009002a0f0425384a50456113c2268237044e0aa4137818b02b2060413f817702da058a2aac009002a001c009801107fe100425584a9047a09040d382b9036208ec1608417080606fc16882d9048610e422485450a7a032406580b88aa7000400583c1045609d42a9827f0316058c0c0817702d9154e000800b00120054001800f0782129c252822b032a0aa40c6823703060dec0bc822702de09bc0b2828104ed) (q (ReplayFast.packedGroup 5 0x51c0a7855b02ae08a413e8301060a0bfc0b0816b02ea05fc0c4855d033606940d782bf037a0b3c16b8557033a0ac40d381b1058206fc16582d105b2075417081d9048a077c0f184c909860e4c18e84bb047210441a3823f083e14fa2abc0010016002400a8003000e004c1ff8401078212cc25584a9094a0074115823d048200d40f981950aae15840c6824503f60c740c182e105be05e416c81d902de0b440f18165037e132414082c106660c2c0ad81b1044e09c40d38269055e089411c83a5093613ea2b2c0010016002400a8003001e001c009800506ce0da41b582e705d20bac1ff840106da0e041e084ab0952129c252821704360884115823d0482044c08a824b022e046c08f8259024a04b409a813d028a1564084811d049e046410e824d06e60ddc17b8249044e08dc10c826d02ae09f40b0856502c609fc13a822906020bec17f84c3009a017c0f1805100c60764020805303aa139425c82d9067a0b4411781bf051a0b040bb81b10302069c0c5819d055115960048015000e004c1ff8401095612a411e824102da15940bb82d1030206fc0c582c1055206c40d3819c8aa700040058009002a001400882e906da0e0425584a5003600340fc85590212042c1d08439089215142a5843b093e12c427b85130766145c1d185148acb00040048015000e004c00282e705d20c3417583ff08020f2425984ab09520074013823d048200d40f981d705b60b6416981d505c207040ec8245058607740f281b30352067c155818d030605e4147822f068a0cf426684b9041207ec27a455f8002002c00480150006003c003801300220d9c1b4836b05d610241b6838107820f2425584a9042e086c1108113022a092c08b811b0ab2042c1d0855f028e04fc09b812f024e096c0908253023a093c08c821d049a0dc4124821f04320f2c1ce83d506fa13cc04b80d7014a03a404880cd019e14ec2828403078e14822afc0010016002400a80070026001400883ff08020f041e484b3095612a400e822b047a090401a81f30ab2042408583a1029e055c13e816102d605d40bf81890aba066c0d281af057e06f4167855f0aca0c1419d8229048a154c170819d034e15b40d8823b0582105c0df82d105b2090c21c85670ac6141c0fd8383070a15a22b2c0010016002400a8003001e001c009800500220ffc200836d07020f2425584a9094e129411e8241006a07cc0eb85590212042c1d0856504860b6c16981c1058606cc0d4819f0aaa08ec20b84030ad60ea41db84310a7a027c05c80d3014a032c0748085010e022406080c301be13e41bf855b045215bc1cc838905fe14140808397078e) (ReplayFast.packedGroup 3 0x75426181e303b115560a380010016002400a800700260ffc20083c1095612a4115823d048200d40f981d70abe1104205824304760b6c16981c1058606cc0a7855502ae066c13e855d02c206240b5817f02e9157e000800b00120054001800f000e004c002801106d60b9c1ff840108120db41c083c1079212cc25584a9094e1294110822b047a090401a81f303ae1564084810b05de0e842af810f040e04040818397073e141404c80c1019a03b405280cb01d203d404280870116023404880a9015e035c07180f309f214ec1bf8499072a154c12182db05a6070416181b30352067c2b2812104b6049c0978137027e))) (q (ReplayFast.packedGroup 2 0x4f40a2803503e6075c2ac81090abe1084220840b048608ec16d82d303820b0c0d982b9033a155409f8137025e049c12d8121049e08741b9837705ee089c11b826d0552055c0c5827d030205840bb816b02da05d40b1817f04fe062413a82a70452066c18082fb056e06c416081bf05960b4411f82d90656) (q (ReplayFast.packedGroup 1 0x3c0038013000a0d9c1b4836b07fe10041b68381078212ac25484a7094a085c10d8221045608f41208113022a092c08b811b023e0964092812d026a) (ReplayFast.packedGroup 0 0x2002c00480150006))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_16 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_16).2 = 0x18000000000000201000002001000048141000090000001040000010002000220 := by rfl
theorem last_16 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x18000000000000201000002001000048141000090000001040000010002000220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_16 ok_16
set_option maxRecDepth 65536 in
private def pr_17 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x61d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_17 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_17).2 = 0x2000000000002000220 := by rfl
theorem last_17 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000002000220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_17 ok_17
set_option maxRecDepth 65536 in
private def pr_18 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x484a30029)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_18 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_18).2 = 0x8000000000000000000000000000000080000000000000000000000000000000 := by rfl
theorem last_18 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000000000000000000000000080000000000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_18 ok_18
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
private theorem unit_pin {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have b12 : plus l z d 12 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 12 = true ↔ (∃ i,(z i).2.val=11 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j3.mpr trivial)
  have b2 : plus l z d 2 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 2 = true ↔ (∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 1 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j4.mpr trivial)
  have b20 : plus l z d 20 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b69 : plus l z d 69 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 69 = true ↔ (∃ i,(z i).2.val=4 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 4 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b50 : plus l z d 50 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 50 = true ↔ (∃ i,(z i).2.val=49 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 49 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
  have b60 : plus l z d 60 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 60 = true ↔ (∃ i,(z i).2.val=59 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 59 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ (∃ i,(z i).2.val=32 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b96 : plus l z d 96 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 96 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b128 : plus l z d 128 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 128 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b64 : plus l z d 64 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 64 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j14.mpr trivial)
  have b84 : plus l z d 84 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 84 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j15.mpr trivial)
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
      exact peel_all [127,255] _ (Reuse27.last_18 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b63,b127]) rfl
    ·
      have b63 : plus l z d 63 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 63 = true ↔ (∃ i,(z i).2.val=62 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 62 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_63) (eq.mp a))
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
          exact peel_all [5,9,25,73] _ (Reuse27.last_17 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl <;> simp [b2,b4,b12,b36]) rfl
        ·
          have b36 : plus l z d 36 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 36 = true ↔ (∃ i,(z i).2.val=35 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 35 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_36) (eq.mp a))
          exact peel_all [5,9,25,40,66,72,100,103,120,126,128,135,138,156,169,192,201,255,256] _ (Reuse27.last_16 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b12,b20,b33,b36,b50,b51,b60,b63,b64,b67,b69,b78,b84,b96,b100,b127,b128]) rfl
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
          exact peel_all [5,9,25,73] _ (Reuse27.last_15 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl <;> simp [b2,b4,b12,b36]) rfl
        ·
          have b36 : plus l z d 36 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 36 = true ↔ (∃ i,(z i).2.val=35 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 35 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_36) (eq.mp a))
          exact peel_all [5,6,9,25,40,66,72,100,103,120,126,128,135,138,156,169,192,200,255,256] _ (Reuse27.last_14 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b20,b33,b36,b50,b51,b60,b63,b64,b67,b69,b78,b84,b96,b100,b127,b128]) rfl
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
      by_cases h_102 : (∃ i,(z i).2.val=37 ∧ (z i).1≠(z 0).1)
      ·
        have b102 : plus l z d 102 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 102 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 37 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_102)
        by_cases h_38 : (∃ i,(z i).2.val=37 ∧ (z i).1=(z 0).1)
        ·
          have b38 : plus l z d 38 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 38 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 37 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_38)
          by_cases h_70 : (∃ i,(z i).2.val=5 ∧ (z i).1≠(z 0).1)
          ·
            have b70 : plus l z d 70 = true := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 70 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 5 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact eq.mpr (h_70)
            by_cases h_6 : (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1)
            ·
              have b6 : plus l z d 6 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 5 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_6)
              exact peel_all [5,9,13] _ (Reuse27.last_13 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl <;> simp [b2,b4,b6]) rfl
            ·
              have b6 : plus l z d 6 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 5 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_6) (eq.mp a))
              exact peel_all [5,9,12,25,40,66,77,100,103,120,127,128,135,138,141,156,169,192,205,254,256] _ (Reuse27.last_12 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b6,b12,b20,b33,b38,b50,b51,b60,b63,b64,b67,b69,b70,b78,b84,b96,b102,b127,b128]) rfl
          ·
            have b70 : plus l z d 70 = false := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 70 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 5 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact Bool.eq_false_iff.mpr (fun a => (h_70) (eq.mp a))
            by_cases h_6 : (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1)
            ·
              have b6 : plus l z d 6 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 5 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_6)
              exact peel_all [5,9,13] _ (Reuse27.last_11 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl <;> simp [b2,b4,b6]) rfl
            ·
              have b6 : plus l z d 6 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 5 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_6) (eq.mp a))
              exact peel_all [5,6,9,25,40,66,77,100,103,120,127,128,135,138,140,156,169,192,205,254,256] _ (Reuse27.last_10 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b20,b33,b38,b50,b51,b60,b63,b64,b67,b69,b70,b78,b84,b96,b102,b127,b128]) rfl
        ·
          have b38 : plus l z d 38 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 38 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 37 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_38) (eq.mp a))
          exact peel_all [5,6,9,25,40,66,76,100,103,120,127,128,135,138,156,169,192,205,254,256] _ (Reuse27.last_9 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b20,b33,b38,b50,b51,b60,b63,b64,b67,b69,b78,b84,b96,b102,b127,b128]) rfl
      ·
        have b102 : plus l z d 102 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 102 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 37 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_102) (eq.mp a))
        by_cases h_38 : (∃ i,(z i).2.val=37 ∧ (z i).1=(z 0).1)
        ·
          have b38 : plus l z d 38 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 38 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 37 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_38)
          exact peel_all [5,6,9,25,40,66,77,100,103,120,127,128,135,138,156,169,192,204,254,256] _ (Reuse27.last_8 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b20,b33,b38,b50,b51,b60,b63,b64,b67,b69,b78,b84,b96,b102,b127,b128]) rfl
        ·
          have b38 : plus l z d 38 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 38 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 37 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_38) (eq.mp a))
          exact peel_all [5,9,25,40,66,76,100,103,120,127,128,135,138,156,169,192,204,254,256] _ (Reuse27.last_7 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b12,b20,b33,b38,b50,b51,b60,b63,b64,b67,b69,b78,b84,b96,b102,b127,b128]) rfl
    ·
      have b63 : plus l z d 63 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 63 = true ↔ (∃ i,(z i).2.val=62 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 62 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_63) (eq.mp a))
      by_cases h_79 : (∃ i,(z i).2.val=14 ∧ (z i).1≠(z 0).1)
      ·
        have b79 : plus l z d 79 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 79 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 14 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_79)
        by_cases h_15 : (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1)
        ·
          have b15 : plus l z d 15 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 14 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_15)
          exact peel_all [31,159] _ (Reuse27.last_6 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b15,b79]) rfl
        ·
          have b15 : plus l z d 15 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 14 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_15) (eq.mp a))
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
              exact peel_all [5,9,17,25] _ (Reuse27.last_5 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl <;> simp [b2,b4,b8,b12]) rfl
            ·
              have b8 : plus l z d 8 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 7 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
              exact peel_all [5,6,9,16,25,40,66,100,103,120,126,128,135,138,145,156,159,169,192,254,256] _ (Reuse27.last_4 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b20,b33,b50,b51,b60,b63,b64,b67,b69,b72,b78,b79,b84,b96,b127,b128]) rfl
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
              exact peel_all [5,9,17,25] _ (Reuse27.last_3 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl <;> simp [b2,b4,b8,b12]) rfl
            ·
              have b8 : plus l z d 8 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 7 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
              exact peel_all [5,9,16,25,40,66,100,103,120,126,128,135,138,144,156,159,169,192,254,256] _ (Reuse27.last_2 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b8,b12,b20,b33,b50,b51,b60,b63,b64,b67,b69,b72,b78,b79,b84,b96,b127,b128]) rfl
      ·
        have b79 : plus l z d 79 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 79 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 14 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_79) (eq.mp a))
        by_cases h_15 : (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1)
        ·
          have b15 : plus l z d 15 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 14 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_15)
          exact peel_all [5,9,25,31,40,66,100,103,120,126,128,135,138,156,158,169,192,254,256] _ (Reuse27.last_1 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b12,b15,b20,b33,b50,b51,b60,b63,b64,b67,b69,b78,b79,b84,b96,b127,b128]) rfl
        ·
          have b15 : plus l z d 15 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 14 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_15) (eq.mp a))
          exact peel_all [5,9,25,30,40,66,100,103,120,126,128,135,138,156,158,169,192,254,256] _ (Reuse27.last_0 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b12,b15,b20,b33,b50,b51,b60,b63,b64,b67,b69,b78,b79,b84,b96,b127,b128]) rfl
