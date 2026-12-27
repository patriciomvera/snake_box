import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 120407060602907)) (leaf 57826173)) (.fork (.fork (leaf 4456905) (leaf 940910596906454227163330347068)) (leaf 478275953455))) (.fork (.fork (.fork (leaf 4260137) (leaf 138005018534011)) (leaf 53689057392)) (.fork (leaf 54516201) (leaf 69823350956087)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 132507057627309)) (leaf 42414448713)) (.fork (.fork (leaf 4538777) (leaf 1158785629363652716749034913876)) (leaf 57731273482311))) (.fork (.fork (.fork (leaf 4407727) (leaf 742796666782183246296282071052)) (leaf 457066963705)) (.fork (leaf 56187573) (leaf 97318524526737))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel))⟩,(monoC true 28 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 601) (leaf 125906229502117)) (leaf 58384725)) (.fork (.fork (leaf 4489627) (leaf 1064685864255900868649226977326)) (leaf 35738356211743))) (.fork (.fork (.fork (leaf 4301323) (leaf 140204578791547)) (leaf 443777786579)) (.fork (leaf 55253571) (leaf 70927023808577)))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 137997233119323)) (leaf 47380054034)) (.fork (.fork (leaf 5218380) (leaf 1252872095844639916863203786938)) (leaf 66527500755017))) (.fork (.fork (.fork (leaf 4424177) (leaf 841863304062557166928214392852)) (leaf 467805692693)) (.fork (leaf 56908557) (leaf 103915996749877))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(endC h 41 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 8 16 6 (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 123709622509721)) (leaf 58219437)) (.fork (.fork (leaf 4473257) (leaf 1010224360840251973481320742936)) (leaf 34636696870935))) (.fork (.fork (.fork (leaf 4276489) (leaf 139105067032699)) (leaf 440421933773)) (.fork (leaf 54876693) (leaf 69827109511271)))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 136901614280857)) (leaf 44562194537)) (.fork (.fork (leaf 4555261) (leaf 1193447346517305449837751713954)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4407803) (leaf 792339658304644129070137147424)) (leaf 463241732871)) (.fork (leaf 56548065) (leaf 100615582834823))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel))⟩,(monoC true 30 11 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 6 13 3 (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,(carry (bothC h 51 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 130307497500845)) (leaf 38521659407)) (.fork (.fork (leaf 4506057) (leaf 1129071441495734758279360872520)) (leaf 52232641437727))) (.fork (.fork (.fork (leaf 4342095) (leaf 141304358904033)) (leaf 452368769771)) (.fork (leaf 55827081) (leaf 89619258433539)))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 138003542139035)) (leaf 50601672770)) (.fork (leaf 53942691) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 4440525) (leaf 911196409186092210184163819568)) (leaf 473711993635)) (.fork (leaf 57285435) (leaf 112711552966797))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩,(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(monoC true 17 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 28 56 9 (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 123709085556881)) (leaf 58022805)) (.fork (.fork (leaf 4456937) (leaf 1010214688548219814063071363096)) (leaf 14844950634499))) (.fork (.fork (.fork (leaf 4260175) (leaf 139104664461493)) (leaf 54628696190)) (.fork (leaf 54696447) (leaf 69826438291535)))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 134702322327605)) (leaf 43085619283)) (.fork (.fork (leaf 4555177) (leaf 1188499817268446144018875940960)) (leaf 62127843418185))) (.fork (.fork (.fork (leaf 4407755) (leaf 767577834835439091427274178582)) (leaf 460288582399)) (.fork (leaf 56367819) (leaf 99516876496949))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel))⟩,(monoC true 29 10 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 633) (leaf 128108474212521)) (leaf 58384765)) (.fork (.fork (leaf 4497955) (leaf 1104319288916514748262704726078)) (leaf 40134925950981))) (.fork (.fork (.fork (leaf 4325755) (leaf 141303956250849)) (leaf 448073278175)) (.fork (leaf 55450203) (leaf 83022322917507)))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 138001394393243)) (leaf 48856629288)) (.fork (leaf 53582199) (leaf 66528440279127))) (.fork (.fork (.fork (leaf 4440475) (leaf 901291679798411096616602468428)) (leaf 470893077275)) (.fork (leaf 57105189) (leaf 109411541508227))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩,(endC h 61 true (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 19 (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,(incC true 26 52 10 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 124801482776643)) (leaf 58384687)) (.fork (.fork (leaf 4473299) (leaf 1049843277505555235159850156072)) (leaf 35737416605737))) (.fork (.fork (.fork (leaf 4292907) (leaf 140203907735727)) (leaf 442166977231)) (.fork (leaf 55056939) (leaf 70926889607261)))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 136905372803241)) (leaf 45636067449)) (.fork (.fork (leaf 5014110) (leaf 1228109365533442170262822191216)) (leaf 65427854876711))) (.fork (.fork (.fork (leaf 4424105) (leaf 827006209981051255601953816590)) (leaf 464852542219)) (.fork (leaf 56728311) (leaf 101716973658265))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩,(endC h 22 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩,(incC true 7 14 5 (by decide +kernel))⟩,⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bothC h 59 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(incC true 22 44 9 (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 132503030849709)) (leaf 40266702889)) (.fork (.fork (leaf 4522465) (leaf 1143928535060736335292688089166)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 4358451) (leaf 698225385127853240133640929290)) (leaf 455456154355)) (.fork (leaf 56007327) (leaf 96218610196615)))) (.fork (.fork (.fork (.fork (leaf 4243821) (leaf 138004481728715)) (leaf 51944013910)) (.fork (leaf 54335955) (leaf 68727329169461))) (.fork (.fork (.fork (leaf 4456849) (leaf 931005867666333557035696324664)) (leaf 475457037097)) (.fork (leaf 57629541) (leaf 117110136316053))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩,(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 29 59 11 (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 123705863905425)) (leaf 57990033)) (.fork (.fork (leaf 4456927) (leaf 990414901474535384244131266576)) (leaf 7147429601283))) (.fork (.fork (.fork (leaf 4260161) (leaf 139103322218701)) (leaf 54225993848)) (.fork (leaf 54663675) (leaf 69825364418591)))) (.fork (.fork (.fork (.fork (leaf 1105924) (leaf 133606435217507)) (leaf 42686259806)) (.fork (.fork (leaf 4538781) (leaf 1183547452574598831010953281630)) (leaf 61029942616163))) (.fork (.fork (.fork (leaf 4407735) (leaf 757673105447744466510940487698)) (leaf 457335431929)) (.fork (leaf 56335047) (leaf 99513654485043))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,(monoC true 29 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,(carry (missingC h 59 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,(incC true 17 35 8 (by decide +kernel))⟩,⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 125908377247941)) (leaf 58384753)) (.fork (.fork (leaf 4489697) (leaf 1079557465668652625655670014100)) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 4309361) (leaf 140204713140347)) (leaf 445120127705)) (.fork (leaf 55417431) (leaf 72019286728707)))) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 138001260044443)) (leaf 48185458718)) (.fork (.fork (leaf 53188935) (leaf 1267728283084220674327277207680)) (leaf 66528305913909))) (.fork (.fork (.fork (leaf 4424189) (leaf 846815668756404478836625522710)) (leaf 470624609051)) (.fork (leaf 57072417) (leaf 107211444477955))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel))⟩,(endC h 55 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,(incC true 9 19 5 (by decide +kernel))⟩,⟨(monoC true 15 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(incC true 26 52 8 (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 123709890928845)) (leaf 58384681)) (.fork (.fork (leaf 4473285) (leaf 1020129090227928585098253926428)) (leaf 35736342749201))) (.fork (.fork (.fork (leaf 4276565) (leaf 139105067229307)) (leaf 441898509007)) (.fork (leaf 55024167) (leaf 70926889525313)))) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 136904835670185)) (leaf 45099130993)) (.fork (.fork (leaf 4972590) (leaf 1208304440598833875863278518376)) (leaf 62129856897103))) (.fork (.fork (.fork (leaf 4424089) (leaf 812149115899509319876720771140)) (leaf 464584073995)) (.fork (leaf 56695539) (leaf 101716973494325))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,(endC h 19 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 7 14 3 (by decide +kernel))⟩,⟨(monoC true 13 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,(incC true 22 44 7 (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 657) (leaf 132503030833297)) (leaf 39058595863)) (.fork (.fork (leaf 4522393) (leaf 1138976170883411369896696709196)) (leaf 56628540153895))) (.fork (.fork (.fork (leaf 4358445) (leaf 653673446877058986333161201670)) (leaf 452637237995)) (.fork (leaf 55974555) (leaf 95115071070253)))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 138004481400955)) (leaf 51407077454)) (.fork (leaf 54303183) (leaf 68726792233005))) (.fork (.fork (.fork (leaf 4440547) (leaf 931005867408065628105368862776)) (leaf 473980461859)) (.fork (leaf 57465681) (leaf 113809185431687))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩,(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,(incC true 14 28 6 (by decide +kernel))⟩,⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 38 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 123709622395033)) (leaf 58186665)) (.fork (.fork (leaf 4465183) (leaf 1010224360840220446634527490072)) (leaf 22541129293829))) (.fork (.fork (.fork (leaf 4260217) (leaf 139105066262651)) (leaf 437334549187)) (.fork (leaf 54843921) (leaf 69826975162423)))) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 134705544077493)) (leaf 43891023967)) (.fork (.fork (leaf 4555257) (leaf 1188499817268455153417690808416)) (leaf 62129454243881))) (.fork (.fork (.fork (leaf 4407775) (leaf 792339655980340863884071403552)) (leaf 461765157637)) (.fork (leaf 56515293) (leaf 99517815234611))))) :=
  ⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(incC true 4 8 2 (by decide +kernel))⟩,⟨(monoC true 12 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(monoC true 21 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 129207986053219)) (leaf 58399683)) (.fork (.fork (leaf 4506025) (leaf 1129066605497276867736515969096)) (leaf 48934106603603))) (.fork (.fork (.fork (leaf 4342043) (leaf 141304224751841)) (leaf 451026428647)) (.fork (leaf 55794309) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 138003407790235)) (leaf 49796268086)) (.fork (leaf 53762445) (leaf 67626072694811))) (.fork (.fork (.fork (leaf 4440493) (leaf 911196409186092209084383756336)) (leaf 472369652513)) (.fork (leaf 57252663) (leaf 112707257376845))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩,(monoC true 31 11 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel))⟩,(incC true 13 26 5 (by decide +kernel))⟩,⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 124801751244899)) (leaf 58384695)) (.fork (.fork (leaf 4473337) (leaf 1049843277800734667185862017064)) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4292977) (leaf 140204578398331)) (leaf 443509318355)) (.fork (leaf 55220799) (leaf 70926889607285)))) (.fork (.fork (.fork (.fork (leaf 4227361) (leaf 136905641205941)) (leaf 46843117578)) (.fork (.fork (leaf 5021748) (leaf 1228113899115955198962762645616)) (leaf 65428391780451))) (.fork (.fork (.fork (leaf 4424149) (leaf 841863303177095435342177665044)) (leaf 467537224469)) (.fork (leaf 56875785) (leaf 102814874558491))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 25 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 24 49 7 (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 132506789388457)) (leaf 41743278143)) (.fork (.fork (leaf 4530727) (leaf 1158785629363652716748094996564)) (leaf 56631493189671))) (.fork (.fork (.fork (leaf 4366867) (leaf 732911281978543932467369525284)) (leaf 455724622579)) (.fork (leaf 56154801) (leaf 97318390276241)))) (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 138004750229731)) (leaf 52883652708)) (.fork (leaf 54483429) (leaf 69823350956063))) (.fork (.fork (.fork (leaf 4456873) (leaf 931005867666333557036501762104)) (leaf 476799378221)) (.fork (leaf 57662313) (leaf 118210990497927))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩,(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel))⟩,(incC true 16 32 7 (by decide +kernel))⟩,⟨(monoC true 19 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 120409073868827)) (leaf 57842559)) (.fork (.fork (leaf 4456919) (leaf 945862961526514563876414799934)) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4260151) (leaf 139100905971885)) (leaf 53823291506)) (.fork (leaf 54532587) (leaf 69825364353055)))) (.fork (.fork (.fork (.fork (leaf 7129) (leaf 133606032564323)) (leaf 42548682827)) (.fork (.fork (leaf 4538779) (leaf 1163737994057491022557568221270)) (leaf 61029808365607))) (.fork (.fork (.fork (leaf 4407731) (leaf 747768376060085868192602570766)) (leaf 457201197817)) (.fork (leaf 56318661) (leaf 97318524526761))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩,(monoC true 28 10 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 36 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩,(incC true 17 35 7 (by decide +kernel))⟩,⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 125907840344261)) (leaf 58384727)) (.fork (.fork (leaf 4489629) (leaf 1074605100974805312646807699506)) (leaf 35738356211759))) (.fork (.fork (.fork (leaf 4309291) (leaf 140204578857083)) (leaf 444985893593)) (.fork (leaf 55401045) (leaf 72018749857795)))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 137997233135739)) (leaf 48051224604)) (.fork (.fork (leaf 53002939) (leaf 1257824460501553204927940493436)) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 4424185) (leaf 846815668756404478286534066198)) (leaf 470490374939)) (.fork (leaf 56924943) (leaf 103915996946589))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 9 19 4 (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 13 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 2 4 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(incC true 26 52 7 (by decide +kernel))⟩,⟨(monoC true 23 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 123709890863261)) (leaf 58383297)) (.fork (.fork (leaf 4473269) (leaf 1015176725534081272640691126410)) (leaf 34636831121435))) (.fork (.fork (.fork (leaf 4276531) (leaf 139105067163771)) (leaf 440556167885)) (.fork (leaf 54893079) (leaf 70926621089857)))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 136904298930329)) (leaf 44964896879)) (.fork (.fork (leaf 4563499) (leaf 1198399711211152762293703704676)) (leaf 62129856897071))) (.fork (.fork (.fork (leaf 4424081) (leaf 792339658304644129070137147440)) (leaf 464449839883)) (.fork (leaf 56679153) (leaf 100617059360903))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 6 13 4 (by decide +kernel))⟩,⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel))⟩,(carry (bothC h 54 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel))⟩,(incC true 22 44 6 (by decide +kernel))⟩,⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 655) (leaf 130307766132963)) (leaf 38655893521)) (.fork (.fork (leaf 4506061) (leaf 1134023806189564056888371396682)) (leaf 56628003282983))) (.fork (.fork (.fork (leaf 4342099) (leaf 141304358969569)) (leaf 452503003883)) (.fork (leaf 55958169) (leaf 91819355463811)))) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 138003676356763)) (leaf 51004375112)) (.fork (leaf 53959077) (leaf 68725718556749))) (.fork (.fork (.fork (leaf 4440533) (leaf 911196409186092210184164016176)) (leaf 473846227747)) (.fork (leaf 57449295) (leaf 112713566560333))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel))⟩,(incC true 14 28 5 (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (missingC h 35 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 123709085556937)) (leaf 58039191)) (.fork (.fork (leaf 4456961) (leaf 1010224359954776731096469012504)) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 4260209) (leaf 139104933028021)) (leaf 435857973953)) (.fork (leaf 54712833) (leaf 69826572574823)))) (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 134702591025205)) (leaf 43488321625)) (.fork (.fork (leaf 4555249) (leaf 1188499817268455153417153937504)) (leaf 62127843434573))) (.fork (.fork (.fork (leaf 4407759) (leaf 767577834835439091427274276886)) (leaf 461630923525)) (.fork (leaf 56498907) (leaf 99517413531813))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(monoC true 29 11 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(monoC true 11 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 20 41 7 (by decide +kernel))⟩,⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 128108474425541)) (leaf 58384767)) (.fork (.fork (leaf 4506001) (leaf 1119166712108022117865006071876)) (leaf 44535523156041))) (.fork (.fork (.fork (leaf 4334095) (leaf 141304224686305)) (leaf 448207512287)) (.fork (leaf 55777923) (leaf 83022725570691)))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 138001528610971)) (leaf 49259331630)) (.fork (leaf 53746059) (leaf 67626072629275))) (.fork (.fork (.fork (leaf 4440477) (leaf 911196408632676376074215096368)) (leaf 472235418401)) (.fork (leaf 57236277) (leaf 110511187370119))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(endC h 62 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 11 22 6 (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 27 55 9 (by decide +kernel))⟩,⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 577) (leaf 124801482793059)) (leaf 58384693)) (.fork (.fork (leaf 4473315) (leaf 1049843277800703140339202981928)) (leaf 35737416622125))) (.fork (.fork (.fork (leaf 4292929) (leaf 140204577906811)) (leaf 443375084243)) (.fork (leaf 55073325) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 136905372803301)) (leaf 46173003905)) (.fork (.fork (leaf 5014111) (leaf 1228113899115946189564484649072)) (leaf 65427989127267))) (.fork (.fork (.fork (leaf 4424137) (leaf 836910939368709853920291733522)) (leaf 467402990357)) (.fork (leaf 56859399) (leaf 101717107974297))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,(endC h 25 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 8 16 3 (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩,⟨(monoC true 23 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 132506252353741)) (leaf 41206341687)) (.fork (.fork (leaf 4522497) (leaf 1153833264669796396540917596242)) (leaf 56630687899719))) (.fork (.fork (.fork (leaf 4358523) (leaf 713101823203087120943374598160)) (leaf 455590388467)) (.fork (leaf 56138415) (leaf 97318389293101)))) (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 138004616012003)) (leaf 52212482138)) (.fork (leaf 54352341) (leaf 68727597867061))) (.fork (.fork (.fork (leaf 4456857) (leaf 931005867666333557036501631032)) (leaf 476665144109)) (.fork (leaf 57645927) (leaf 118207768879239))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bothC h 26 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(monoC true 19 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 44 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 30 61 9 (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 123705863938201)) (leaf 58006419)) (.fork (.fork (leaf 4456929) (leaf 990414902064898750246514917392)) (leaf 11545476112387))) (.fork (.fork (.fork (leaf 4260169) (leaf 139104127393965)) (leaf 54494462076)) (.fork (leaf 54680061) (leaf 69826438291503)))) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 134702322065461)) (leaf 42817151055)) (.fork (.fork (leaf 4538825) (leaf 1188490447982663666200514658400)) (leaf 62126769446957))) (.fork (.fork (.fork (leaf 4407743) (leaf 762606125262424593148619816980)) (leaf 460154348287)) (.fork (leaf 56351433) (leaf 99516339658901))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,(carry (bothC h 38 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(incC true 19 38 7 (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 625) (leaf 127008827564131)) (leaf 58384761)) (.fork (.fork (leaf 4489713) (leaf 1084492905179650891422031331382)) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 4325697) (leaf 141303419363561)) (leaf 445254361817)) (.fork (leaf 55433817) (leaf 76425118900227)))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 138001260109979)) (leaf 48453926946)) (.fork (.fork (leaf 53565813) (leaf 2431034422976244434814670925645829369170640906)) (leaf 66528440279095))) (.fork (.fork (.fork (leaf 4432411) (leaf 846815668756404478836625522758)) (leaf 470758843163)) (.fork (leaf 57088803) (leaf 109411004637315))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(endC h 59 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(monoC true 15 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 124801482776611)) (leaf 58384685)) (.fork (.fork (leaf 4473289) (leaf 1049828770395719859609753681960)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 4276601) (leaf 140202833862871)) (leaf 442032743119)) (.fork (leaf 55040553) (leaf 70926889590849)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 136904835899593)) (leaf 45501833335)) (.fork (.fork (leaf 4972718) (leaf 1208304440598833875863278780520)) (leaf 65427854778423))) (.fork (.fork (.fork (leaf 4424093) (leaf 822024830477183337389646970892)) (leaf 464718308107)) (.fork (leaf 56711925) (leaf 101716973625397))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel))⟩,(incC true 7 14 4 (by decide +kernel))⟩,⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 132503030833321)) (leaf 39729766433)) (.fork (.fork (leaf 4522397) (leaf 1138976170883411369896697168012)) (leaf 56628540203047))) (.fork (.fork (.fork (leaf 4358447) (leaf 688339998553290462583100424198)) (leaf 452771472107)) (.fork (leaf 55990941) (leaf 95119231787051)))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 138004481663099)) (leaf 51809779796)) (.fork (leaf 54319569) (leaf 68727060930605))) (.fork (.fork (.fork (leaf 4440549) (leaf 931005867666333555936184696888)) (leaf 475322802985)) (.fork (leaf 57613155) (leaf 113812943986823))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel))⟩,(carry (bothC h 15 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩,⟨(monoC true 18 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 41 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 123709622493337)) (leaf 58203051)) (.fork (.fork (leaf 4473241) (leaf 1010224360840251973481186525208)) (leaf 29140078338053))) (.fork (.fork (.fork (leaf 4268551) (leaf 139105066770555)) (leaf 437468783299)) (.fork (leaf 54860307) (leaf 69826975162455)))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 134705812644067)) (leaf 44025258081)) (.fork (.fork (leaf 4555259) (leaf 1188499817268455153417691201632)) (leaf 62129454243913))) (.fork (.fork (.fork (leaf 4407779) (leaf 792339658304644127970357018656)) (leaf 463107498759)) (.fork (leaf 56531679) (leaf 99517816021045))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel))⟩,(monoC true 30 10 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 4 8 3 (by decide +kernel))⟩,⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(incC true 21 42 7 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 643) (leaf 130304007577645)) (leaf 38118957065)) (.fork (.fork (leaf 4506029) (leaf 1129071441495734758279226654792)) (leaf 52229017165851))) (.fork (.fork (.fork (leaf 4342093) (leaf 141304358772959)) (leaf 451160662759)) (.fork (leaf 55810695) (leaf 85218258313243)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 138003407855771)) (leaf 50064736314)) (.fork (leaf 53926305) (leaf 67626206978075))) (.fork (.fork (.fork (leaf 4440501) (leaf 911196409186092210183895384112)) (leaf 473577759523)) (.fork (leaf 57269049) (leaf 112711552868493))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (bothC h 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide)) (by decide +kernel))⟩,(incC true 13 26 6 (by decide +kernel))⟩,⟨(monoC true 17 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 28 56 8 (by decide +kernel))⟩,⟨(monoC true 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 124802288115811)) (leaf 58384705)) (.fork (.fork (leaf 4489617) (leaf 1059748007188411278803332268172)) (leaf 35738356146207))) (.fork (.fork (.fork (leaf 4292989) (leaf 140204578660475)) (leaf 443643552467)) (.fork (leaf 55237185) (leaf 70927023743041)))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 137997098901595)) (leaf 47245819920)) (.fork (.fork (leaf 5021876) (leaf 1247920940039696207939779362936)) (leaf 66527500754985))) (.fork (.fork (.fork (leaf 4424161) (leaf 841863304062557165278745624596)) (leaf 467671458581)) (.fork (leaf 56892171) (leaf 103915728511021))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,(endC h 31 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 8 16 5 (by decide +kernel))⟩,⟨(monoC true 14 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 25 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 24 49 8 (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 681) (leaf 132506789388489)) (leaf 41877512257)) (.fork (.fork (leaf 4538769) (leaf 1158785629363652716749034520660)) (leaf 57731273482279))) (.fork (.fork (.fork (leaf 4407707) (leaf 737863646672391243276268879882)) (leaf 455858856691)) (.fork (leaf 56171187) (leaf 97318390292525)))) (.fork (.fork (.fork (.fork (leaf 4260105) (leaf 138005018271867)) (leaf 53286355050)) (.fork (leaf 54499815) (leaf 69823350956079))) (.fork (.fork (.fork (leaf 4456879) (leaf 935920755438411884356153589818)) (leaf 476933612333)) (.fork (leaf 57809787) (leaf 120406925860891))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(incC true 16 32 8 (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,(incC true 30 61 11 (by decide +kernel))⟩,⟨(monoC true 28 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 120407060602907)) (leaf 57826173)) (.fork (.fork (leaf 4456905) (leaf 940910596906454227163330347068)) (leaf 478275953455))) (.fork (.fork (.fork (leaf 4260137) (leaf 138005018534011)) (leaf 53689057392)) (.fork (leaf 54516201) (leaf 69823350956087)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 132507057627309)) (leaf 42414448713)) (.fork (.fork (leaf 4538777) (leaf 1158785629363652716749034913876)) (leaf 57731273482311))) (.fork (.fork (.fork (leaf 4407727) (leaf 742796666782183246296282071052)) (leaf 457066963705)) (.fork (leaf 56187573) (leaf 97318524526737))))) (.fork (.fork (.fork (.fork (.fork (leaf 601) (leaf 125906229502117)) (leaf 58384725)) (.fork (.fork (leaf 4489627) (leaf 1064685864255900868649226977326)) (leaf 35738356211743))) (.fork (.fork (.fork (leaf 4301323) (leaf 140204578791547)) (leaf 443777786579)) (.fork (leaf 55253571) (leaf 70927023808577)))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 137997233119323)) (leaf 47380054034)) (.fork (.fork (leaf 5218380) (leaf 1252872095844639916863203786938)) (leaf 66527500755017))) (.fork (.fork (.fork (leaf 4424177) (leaf 841863304062557166928214392852)) (leaf 467805692693)) (.fork (leaf 56908557) (leaf 103915996749877)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 123709622509721)) (leaf 58219437)) (.fork (.fork (leaf 4473257) (leaf 1010224360840251973481320742936)) (leaf 34636696870935))) (.fork (.fork (.fork (leaf 4276489) (leaf 139105067032699)) (leaf 440421933773)) (.fork (leaf 54876693) (leaf 69827109511271)))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 136901614280857)) (leaf 44562194537)) (.fork (.fork (leaf 4555261) (leaf 1193447346517305449837751713954)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4407803) (leaf 792339658304644129070137147424)) (leaf 463241732871)) (.fork (leaf 56548065) (leaf 100615582834823))))) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 130307497500845)) (leaf 38521659407)) (.fork (.fork (leaf 4506057) (leaf 1129071441495734758279360872520)) (leaf 52232641437727))) (.fork (.fork (.fork (leaf 4342095) (leaf 141304358904033)) (leaf 452368769771)) (.fork (leaf 55827081) (leaf 89619258433539)))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 138003542139035)) (leaf 50601672770)) (.fork (leaf 53942691) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 4440525) (leaf 911196409186092210184163819568)) (leaf 473711993635)) (.fork (leaf 57285435) (leaf 112711552966797))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 123709085556881)) (leaf 58022805)) (.fork (.fork (leaf 4456937) (leaf 1010214688548219814063071363096)) (leaf 14844950634499))) (.fork (.fork (.fork (leaf 4260175) (leaf 139104664461493)) (leaf 54628696190)) (.fork (leaf 54696447) (leaf 69826438291535)))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 134702322327605)) (leaf 43085619283)) (.fork (.fork (leaf 4555177) (leaf 1188499817268446144018875940960)) (leaf 62127843418185))) (.fork (.fork (.fork (leaf 4407755) (leaf 767577834835439091427274178582)) (leaf 460288582399)) (.fork (leaf 56367819) (leaf 99516876496949))))) (.fork (.fork (.fork (.fork (.fork (leaf 633) (leaf 128108474212521)) (leaf 58384765)) (.fork (.fork (leaf 4497955) (leaf 1104319288916514748262704726078)) (leaf 40134925950981))) (.fork (.fork (.fork (leaf 4325755) (leaf 141303956250849)) (leaf 448073278175)) (.fork (leaf 55450203) (leaf 83022322917507)))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 138001394393243)) (leaf 48856629288)) (.fork (leaf 53582199) (leaf 66528440279127))) (.fork (.fork (.fork (leaf 4440475) (leaf 901291679798411096616602468428)) (leaf 470893077275)) (.fork (leaf 57105189) (leaf 109411541508227)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 124801482776643)) (leaf 58384687)) (.fork (.fork (leaf 4473299) (leaf 1049843277505555235159850156072)) (leaf 35737416605737))) (.fork (.fork (.fork (leaf 4292907) (leaf 140203907735727)) (leaf 442166977231)) (.fork (leaf 55056939) (leaf 70926889607261)))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 136905372803241)) (leaf 45636067449)) (.fork (.fork (leaf 5014110) (leaf 1228109365533442170262822191216)) (leaf 65427854876711))) (.fork (.fork (.fork (leaf 4424105) (leaf 827006209981051255601953816590)) (leaf 464852542219)) (.fork (leaf 56728311) (leaf 101716973658265))))) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 132503030849709)) (leaf 40266702889)) (.fork (.fork (leaf 4522465) (leaf 1143928535060736335292688089166)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 4358451) (leaf 698225385127853240133640929290)) (leaf 455456154355)) (.fork (leaf 56007327) (leaf 96218610196615)))) (.fork (.fork (.fork (.fork (leaf 4243821) (leaf 138004481728715)) (leaf 51944013910)) (.fork (leaf 54335955) (leaf 68727329169461))) (.fork (.fork (.fork (leaf 4456849) (leaf 931005867666333557035696324664)) (leaf 475457037097)) (.fork (leaf 57629541) (leaf 117110136316053)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 123705863905425)) (leaf 57990033)) (.fork (.fork (leaf 4456927) (leaf 990414901474535384244131266576)) (leaf 7147429601283))) (.fork (.fork (.fork (leaf 4260161) (leaf 139103322218701)) (leaf 54225993848)) (.fork (leaf 54663675) (leaf 69825364418591)))) (.fork (.fork (.fork (.fork (leaf 1105924) (leaf 133606435217507)) (leaf 42686259806)) (.fork (.fork (leaf 4538781) (leaf 1183547452574598831010953281630)) (leaf 61029942616163))) (.fork (.fork (.fork (leaf 4407735) (leaf 757673105447744466510940487698)) (leaf 457335431929)) (.fork (leaf 56335047) (leaf 99513654485043))))) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 125908377247941)) (leaf 58384753)) (.fork (.fork (leaf 4489697) (leaf 1079557465668652625655670014100)) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 4309361) (leaf 140204713140347)) (leaf 445120127705)) (.fork (leaf 55417431) (leaf 72019286728707)))) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 138001260044443)) (leaf 48185458718)) (.fork (.fork (leaf 53188935) (leaf 1267728283084220674327277207680)) (leaf 66528305913909))) (.fork (.fork (.fork (leaf 4424189) (leaf 846815668756404478836625522710)) (leaf 470624609051)) (.fork (leaf 57072417) (leaf 107211444477955)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 123709890928845)) (leaf 58384681)) (.fork (.fork (leaf 4473285) (leaf 1020129090227928585098253926428)) (leaf 35736342749201))) (.fork (.fork (.fork (leaf 4276565) (leaf 139105067229307)) (leaf 441898509007)) (.fork (leaf 55024167) (leaf 70926889525313)))) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 136904835670185)) (leaf 45099130993)) (.fork (.fork (leaf 4972590) (leaf 1208304440598833875863278518376)) (leaf 62129856897103))) (.fork (.fork (.fork (leaf 4424089) (leaf 812149115899509319876720771140)) (leaf 464584073995)) (.fork (leaf 56695539) (leaf 101716973494325))))) (.fork (.fork (.fork (.fork (.fork (leaf 657) (leaf 132503030833297)) (leaf 39058595863)) (.fork (.fork (leaf 4522393) (leaf 1138976170883411369896696709196)) (leaf 56628540153895))) (.fork (.fork (.fork (leaf 4358445) (leaf 653673446877058986333161201670)) (leaf 452637237995)) (.fork (leaf 55974555) (leaf 95115071070253)))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 138004481400955)) (leaf 51407077454)) (.fork (leaf 54303183) (leaf 68726792233005))) (.fork (.fork (.fork (leaf 4440547) (leaf 931005867408065628105368862776)) (leaf 473980461859)) (.fork (leaf 57465681) (leaf 113809185431687))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 123709622395033)) (leaf 58186665)) (.fork (.fork (leaf 4465183) (leaf 1010224360840220446634527490072)) (leaf 22541129293829))) (.fork (.fork (.fork (leaf 4260217) (leaf 139105066262651)) (leaf 437334549187)) (.fork (leaf 54843921) (leaf 69826975162423)))) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 134705544077493)) (leaf 43891023967)) (.fork (.fork (leaf 4555257) (leaf 1188499817268455153417690808416)) (leaf 62129454243881))) (.fork (.fork (.fork (leaf 4407775) (leaf 792339655980340863884071403552)) (leaf 461765157637)) (.fork (leaf 56515293) (leaf 99517815234611))))) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 129207986053219)) (leaf 58399683)) (.fork (.fork (leaf 4506025) (leaf 1129066605497276867736515969096)) (leaf 48934106603603))) (.fork (.fork (.fork (leaf 4342043) (leaf 141304224751841)) (leaf 451026428647)) (.fork (leaf 55794309) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 138003407790235)) (leaf 49796268086)) (.fork (leaf 53762445) (leaf 67626072694811))) (.fork (.fork (.fork (leaf 4440493) (leaf 911196409186092209084383756336)) (leaf 472369652513)) (.fork (leaf 57252663) (leaf 112707257376845)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 124801751244899)) (leaf 58384695)) (.fork (.fork (leaf 4473337) (leaf 1049843277800734667185862017064)) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4292977) (leaf 140204578398331)) (leaf 443509318355)) (.fork (leaf 55220799) (leaf 70926889607285)))) (.fork (.fork (.fork (.fork (leaf 4227361) (leaf 136905641205941)) (leaf 46843117578)) (.fork (.fork (leaf 5021748) (leaf 1228113899115955198962762645616)) (leaf 65428391780451))) (.fork (.fork (.fork (leaf 4424149) (leaf 841863303177095435342177665044)) (leaf 467537224469)) (.fork (leaf 56875785) (leaf 102814874558491))))) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 132506789388457)) (leaf 41743278143)) (.fork (.fork (leaf 4530727) (leaf 1158785629363652716748094996564)) (leaf 56631493189671))) (.fork (.fork (.fork (leaf 4366867) (leaf 732911281978543932467369525284)) (leaf 455724622579)) (.fork (leaf 56154801) (leaf 97318390276241)))) (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 138004750229731)) (leaf 52883652708)) (.fork (leaf 54483429) (leaf 69823350956063))) (.fork (.fork (.fork (leaf 4456873) (leaf 931005867666333557036501762104)) (leaf 476799378221)) (.fork (leaf 57662313) (leaf 118210990497927))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 120409073868827)) (leaf 57842559)) (.fork (.fork (leaf 4456919) (leaf 945862961526514563876414799934)) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4260151) (leaf 139100905971885)) (leaf 53823291506)) (.fork (leaf 54532587) (leaf 69825364353055)))) (.fork (.fork (.fork (.fork (leaf 7129) (leaf 133606032564323)) (leaf 42548682827)) (.fork (.fork (leaf 4538779) (leaf 1163737994057491022557568221270)) (leaf 61029808365607))) (.fork (.fork (.fork (leaf 4407731) (leaf 747768376060085868192602570766)) (leaf 457201197817)) (.fork (leaf 56318661) (leaf 97318524526761))))) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 125907840344261)) (leaf 58384727)) (.fork (.fork (leaf 4489629) (leaf 1074605100974805312646807699506)) (leaf 35738356211759))) (.fork (.fork (.fork (leaf 4309291) (leaf 140204578857083)) (leaf 444985893593)) (.fork (leaf 55401045) (leaf 72018749857795)))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 137997233135739)) (leaf 48051224604)) (.fork (.fork (leaf 53002939) (leaf 1257824460501553204927940493436)) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 4424185) (leaf 846815668756404478286534066198)) (leaf 470490374939)) (.fork (leaf 56924943) (leaf 103915996946589)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 123709890863261)) (leaf 58383297)) (.fork (.fork (leaf 4473269) (leaf 1015176725534081272640691126410)) (leaf 34636831121435))) (.fork (.fork (.fork (leaf 4276531) (leaf 139105067163771)) (leaf 440556167885)) (.fork (leaf 54893079) (leaf 70926621089857)))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 136904298930329)) (leaf 44964896879)) (.fork (.fork (leaf 4563499) (leaf 1198399711211152762293703704676)) (leaf 62129856897071))) (.fork (.fork (.fork (leaf 4424081) (leaf 792339658304644129070137147440)) (leaf 464449839883)) (.fork (leaf 56679153) (leaf 100617059360903))))) (.fork (.fork (.fork (.fork (.fork (leaf 655) (leaf 130307766132963)) (leaf 38655893521)) (.fork (.fork (leaf 4506061) (leaf 1134023806189564056888371396682)) (leaf 56628003282983))) (.fork (.fork (.fork (leaf 4342099) (leaf 141304358969569)) (leaf 452503003883)) (.fork (leaf 55958169) (leaf 91819355463811)))) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 138003676356763)) (leaf 51004375112)) (.fork (leaf 53959077) (leaf 68725718556749))) (.fork (.fork (.fork (leaf 4440533) (leaf 911196409186092210184164016176)) (leaf 473846227747)) (.fork (leaf 57449295) (leaf 112713566560333))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 123709085556937)) (leaf 58039191)) (.fork (.fork (leaf 4456961) (leaf 1010224359954776731096469012504)) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 4260209) (leaf 139104933028021)) (leaf 435857973953)) (.fork (leaf 54712833) (leaf 69826572574823)))) (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 134702591025205)) (leaf 43488321625)) (.fork (.fork (leaf 4555249) (leaf 1188499817268455153417153937504)) (leaf 62127843434573))) (.fork (.fork (.fork (leaf 4407759) (leaf 767577834835439091427274276886)) (leaf 461630923525)) (.fork (leaf 56498907) (leaf 99517413531813))))) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 128108474425541)) (leaf 58384767)) (.fork (.fork (leaf 4506001) (leaf 1119166712108022117865006071876)) (leaf 44535523156041))) (.fork (.fork (.fork (leaf 4334095) (leaf 141304224686305)) (leaf 448207512287)) (.fork (leaf 55777923) (leaf 83022725570691)))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 138001528610971)) (leaf 49259331630)) (.fork (leaf 53746059) (leaf 67626072629275))) (.fork (.fork (.fork (leaf 4440477) (leaf 911196408632676376074215096368)) (leaf 472235418401)) (.fork (leaf 57236277) (leaf 110511187370119)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 577) (leaf 124801482793059)) (leaf 58384693)) (.fork (.fork (leaf 4473315) (leaf 1049843277800703140339202981928)) (leaf 35737416622125))) (.fork (.fork (.fork (leaf 4292929) (leaf 140204577906811)) (leaf 443375084243)) (.fork (leaf 55073325) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 136905372803301)) (leaf 46173003905)) (.fork (.fork (leaf 5014111) (leaf 1228113899115946189564484649072)) (leaf 65427989127267))) (.fork (.fork (.fork (leaf 4424137) (leaf 836910939368709853920291733522)) (leaf 467402990357)) (.fork (leaf 56859399) (leaf 101717107974297))))) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 132506252353741)) (leaf 41206341687)) (.fork (.fork (leaf 4522497) (leaf 1153833264669796396540917596242)) (leaf 56630687899719))) (.fork (.fork (.fork (leaf 4358523) (leaf 713101823203087120943374598160)) (leaf 455590388467)) (.fork (leaf 56138415) (leaf 97318389293101)))) (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 138004616012003)) (leaf 52212482138)) (.fork (leaf 54352341) (leaf 68727597867061))) (.fork (.fork (.fork (leaf 4456857) (leaf 931005867666333557036501631032)) (leaf 476665144109)) (.fork (leaf 57645927) (leaf 118207768879239)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 123705863938201)) (leaf 58006419)) (.fork (.fork (leaf 4456929) (leaf 990414902064898750246514917392)) (leaf 11545476112387))) (.fork (.fork (.fork (leaf 4260169) (leaf 139104127393965)) (leaf 54494462076)) (.fork (leaf 54680061) (leaf 69826438291503)))) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 134702322065461)) (leaf 42817151055)) (.fork (.fork (leaf 4538825) (leaf 1188490447982663666200514658400)) (leaf 62126769446957))) (.fork (.fork (.fork (leaf 4407743) (leaf 762606125262424593148619816980)) (leaf 460154348287)) (.fork (leaf 56351433) (leaf 99516339658901))))) (.fork (.fork (.fork (.fork (.fork (leaf 625) (leaf 127008827564131)) (leaf 58384761)) (.fork (.fork (leaf 4489713) (leaf 1084492905179650891422031331382)) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 4325697) (leaf 141303419363561)) (leaf 445254361817)) (.fork (leaf 55433817) (leaf 76425118900227)))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 138001260109979)) (leaf 48453926946)) (.fork (.fork (leaf 53565813) (leaf 2431034422976244434814670925645829369170640906)) (leaf 66528440279095))) (.fork (.fork (.fork (leaf 4432411) (leaf 846815668756404478836625522758)) (leaf 470758843163)) (.fork (leaf 57088803) (leaf 109411004637315)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 124801482776611)) (leaf 58384685)) (.fork (.fork (leaf 4473289) (leaf 1049828770395719859609753681960)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 4276601) (leaf 140202833862871)) (leaf 442032743119)) (.fork (leaf 55040553) (leaf 70926889590849)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 136904835899593)) (leaf 45501833335)) (.fork (.fork (leaf 4972718) (leaf 1208304440598833875863278780520)) (leaf 65427854778423))) (.fork (.fork (.fork (leaf 4424093) (leaf 822024830477183337389646970892)) (leaf 464718308107)) (.fork (leaf 56711925) (leaf 101716973625397))))) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 132503030833321)) (leaf 39729766433)) (.fork (.fork (leaf 4522397) (leaf 1138976170883411369896697168012)) (leaf 56628540203047))) (.fork (.fork (.fork (leaf 4358447) (leaf 688339998553290462583100424198)) (leaf 452771472107)) (.fork (leaf 55990941) (leaf 95119231787051)))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 138004481663099)) (leaf 51809779796)) (.fork (leaf 54319569) (leaf 68727060930605))) (.fork (.fork (.fork (leaf 4440549) (leaf 931005867666333555936184696888)) (leaf 475322802985)) (.fork (leaf 57613155) (leaf 113812943986823))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 123709622493337)) (leaf 58203051)) (.fork (.fork (leaf 4473241) (leaf 1010224360840251973481186525208)) (leaf 29140078338053))) (.fork (.fork (.fork (leaf 4268551) (leaf 139105066770555)) (leaf 437468783299)) (.fork (leaf 54860307) (leaf 69826975162455)))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 134705812644067)) (leaf 44025258081)) (.fork (.fork (leaf 4555259) (leaf 1188499817268455153417691201632)) (leaf 62129454243913))) (.fork (.fork (.fork (leaf 4407779) (leaf 792339658304644127970357018656)) (leaf 463107498759)) (.fork (leaf 56531679) (leaf 99517816021045))))) (.fork (.fork (.fork (.fork (.fork (leaf 643) (leaf 130304007577645)) (leaf 38118957065)) (.fork (.fork (leaf 4506029) (leaf 1129071441495734758279226654792)) (leaf 52229017165851))) (.fork (.fork (.fork (leaf 4342093) (leaf 141304358772959)) (leaf 451160662759)) (.fork (leaf 55810695) (leaf 85218258313243)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 138003407855771)) (leaf 50064736314)) (.fork (leaf 53926305) (leaf 67626206978075))) (.fork (.fork (.fork (leaf 4440501) (leaf 911196409186092210183895384112)) (leaf 473577759523)) (.fork (leaf 57269049) (leaf 112711552868493)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 124802288115811)) (leaf 58384705)) (.fork (.fork (leaf 4489617) (leaf 1059748007188411278803332268172)) (leaf 35738356146207))) (.fork (.fork (.fork (leaf 4292989) (leaf 140204578660475)) (leaf 443643552467)) (.fork (leaf 55237185) (leaf 70927023743041)))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 137997098901595)) (leaf 47245819920)) (.fork (.fork (leaf 5021876) (leaf 1247920940039696207939779362936)) (leaf 66527500754985))) (.fork (.fork (.fork (leaf 4424161) (leaf 841863304062557165278745624596)) (leaf 467671458581)) (.fork (leaf 56892171) (leaf 103915728511021))))) (.fork (.fork (.fork (.fork (.fork (leaf 681) (leaf 132506789388489)) (leaf 41877512257)) (.fork (.fork (leaf 4538769) (leaf 1158785629363652716749034520660)) (leaf 57731273482279))) (.fork (.fork (.fork (leaf 4407707) (leaf 737863646672391243276268879882)) (leaf 455858856691)) (.fork (leaf 56171187) (leaf 97318390292525)))) (.fork (.fork (.fork (.fork (leaf 4260105) (leaf 138005018271867)) (leaf 53286355050)) (.fork (leaf 54499815) (leaf 69823350956079))) (.fork (.fork (.fork (leaf 4456879) (leaf 935920755438411884356153589818)) (leaf 476933612333)) (.fork (leaf 57809787) (leaf 120406925860891))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h ori sub fit),(bLLLLR h ori sub fit)⟩,⟨(bLLLRL h ori sub fit),(bLLLRR h ori sub fit)⟩⟩,⟨⟨(bLLRLL h ori sub fit),(bLLRLR h ori sub fit)⟩,⟨(bLLRRL h ori sub fit),(bLLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bLRLLL h ori sub fit),(bLRLLR h ori sub fit)⟩,⟨(bLRLRL h ori sub fit),(bLRLRR h ori sub fit)⟩⟩,⟨⟨(bLRRLL h ori sub fit),(bLRRLR h ori sub fit)⟩,⟨(bLRRRL h ori sub fit),(bLRRRR h ori sub fit)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h ori sub fit),(bRLLLR h ori sub fit)⟩,⟨(bRLLRL h ori sub fit),(bRLLRR h ori sub fit)⟩⟩,⟨⟨(bRLRLL h ori sub fit),(bRLRLR h ori sub fit)⟩,⟨(bRLRRL h ori sub fit),(bRLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bRRLLL h ori sub fit),(bRRLLR h ori sub fit)⟩,⟨(bRRLRL h ori sub fit),(bRRLRR h ori sub fit)⟩⟩,⟨⟨(bRRRLL h ori sub fit),(bRRRLR h ori sub fit)⟩,⟨(bRRRRL h ori sub fit),(bRRRRR h ori sub fit)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr_0 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x133c18984d28afb00040058009002a003c00380130022106c20c8417074e0ec41f28017008a097c1338271045e0e8c1d2825d04c2058c145828f02d215b40af857d0aee098c14981730ade0a7c137817908d2123c2338181050e062422f819104f6066416b819f039e06940e382bb037e06b40db81b5035e06f415e81c5034e07340d082d50336077c0c982df031609f40c18421054e15e4142845108ba143429280fb021a03ba2bcc03f0ada05740af8259072e0dec2bc83d90b0209a22bbc01107e215da2c0c007000a01142b6815d061e0c641af84bd06b213f22bcc0010016002400a8003001e001c00980050022106420b8427074e0ec41f28017004e011412f826704e208bc11f83a3074a0974130816305160a3c0b4856d02ba057c18e850d0af6035407d813508d2123c1ee846701ce043409e828704c6033c077812d08be0dec149855104f605cc21082d7053e14940e78179089e11340e38181037e06240db8191035e066415e819f034e06940d082bb033606b40c981b5031606f40c182cb02f60a9c13b82a10af20a64132831309a60eec18c851d04d115f6000800b00120054001800700260014008841b0832105c1d383b107ca005c00f8027008a097c1338271045e08fc1d183a5060e0974130816305160a3c0b4856d02ba057c18e830f078e0fe41e783d507921124131829302e60a7c0bc8181031206440cc819f034a0aec0d681b5037a07140e6856f04de123c143845f04f60b5416b81df039e079416f81c7059607b413e81bf04ee0b9421881b706f20bac0d784c7057a069c0d0819b0326062c155818302f60a9c150829904ca15f41cb8579046e0c4c28884d3026a0eec18d8319027a09ac134812d0772145a2bec003000a004400b801f004e08bc11f856d02ba0c74142857d046e0c4c288810f028204a40a98127029a15fc26983bb068e0a0421d845b0952156a2bfc04104b60e542af845b050115f6000800b0012001c00980050022107c20c8417004e00bc0208045047e0e9418383250ada057418e857904b60e541cc828109c2137c21d845b065a09242af84db023a02cc09480bd024e02e42ad84c507760c842664579800a0044013823f0ada057418e84cf076a0c6c280815506e60584122456f8002002c0038013082e0ec413382b70ade066c150819302f6062c0c145758002002c0048015001e001c00980050836106420b83a707620f9400b801f004e00fc022825f04ce09c4021822f047e0e8c1d2822d04ba0984108816305160a3c0b4816d02e20a740bb817f030e063c0cb856d02ba057c18e849f093a129413782b3034a0aec0d681b5037a07142b9828708be09ec16c81d1039207040dc81b1057e06a415b819b0326062c0c1856b036e06fc0e381cf05ae07840f382e103de09f417381fb05da0bcc10482f9041e084c10f857509660964229845108ba15ec1e38513017e039c06a80e30a22157c11b845b05020e541a384ce8af70004005800f00220e9c00b822f0ada057c28680d501f6039c08680bf01d6144c1f8840708260f8c28a45758ada0574142839706f615d22b5c0010016001c00980110832105c1d383b107ca011412f826704e20e8c1d2825d04c2058c145828f02d205b40b8829d0ada057c0d782c3057a069c15a8199032206240c08179054a0a7c0b9829304c60fc42038413078e15ac2bb8269081a0ca413945758002002c00180070026001420f8417002e008c022822f07460e94183856d02ba057c18e830f039e0b4416b81e103ce07bc17381fb05e6082410782130436087410f8227098e0f342ba857b09fa0d841af833f096a016c0378049009e12e42628321047613222bdc0010016003c00380130022105c1d383b1002e00f4022825f04ce08bc1d183a504ba09840b1828b051e05a42b6815f04ae0da41b38279092e15ec2bc83f104c6144c14980bf02e6039c14f80d502f214340c083db031209b415781908af70004005800f074e0f94017856d02be0f1c1fc851301d204840868129020604642a182490a7515e6000800b001e001c0098005082e0e9c1d88017003e009c022825f04ce08bc11f83a3074a0974130816305160a3c0b4856d02ba057c18e857704c6144c14980bf02e6039c14f80d5054e142c286823707b2133c18c82688aef004400b822f0ada057c203841307c6145428580eb021a03ea2bac0310496104427d836904f115ce000800b0012000c00380130022106420b83a707620f9400b8031008a097c1338271008608bc1d183a5060e0c94116825d04c2058c145828f02d215b40af82ff05fa082417b821305e60884111822703f60b9c0f781e703c207640e881c9038206e40d882bf03520adc0cd81930316060c0bd82a10ade0a4c13183f1080e104c1f183c70a2a03ac08680fb0a12142c228824b0822103c20682850ae20b5c13d836f06e20db426e827705960b4413c836909c915c62b6815d039e0b3c0e382cb04f206fc13b8369036e0d9416184f506c209ca2b7c0010016000c00780070026106420b83b107ca099c138817305320a7c1328179075e060413d818905ae06440e78199038e0ad40df81a7036e06bc15e456d82b605622b5c011002e08bc1f183c707b2145428480eb021a03ea2b4c009002a001c009841d05e60bc40fd820705ce0bf413f8493050d) (q (ReplayFast.packedGroup 6 0x6c415f81a9056e066c0c9818b030605ec15382a10af20a64132837d0ade133412d82370a2215340878129024915fe000800b00120054001800f000e004c002841f0832105c1d383b107ca005c00f8027007e011412f826704e2010c117823f07460e94116825d04c2058c145828f02d215b40ae815f063a0e8412c83910afe161422383650b0211c424884810802100c23782870506098c13782ff052615ac1048173036e0bcc14f81bf03f605e4173818103de06240f3819103c207640e881c9059a070413b81b907f206c429f82bf01e606a408682b701f60abc286850b07b608dc136838109a11606000800b00120054001800f000e004c002841b083e106420b83a707620f9400b801f004e011412f826704e2010c117823f07460e94116825d04c2058c145828f02d215b40ae815f063a09ec16c81d10b020bfc104857304de11fc1ee828304c60bcc14981fb02e60b9c14f81ef02f2079c0c081e103120b5c0c881cf0332071c0cf81bf034a06dc15d81af035a0af40da81a7037a06840e282cb0336073413b819305aa10541fc818b03be060c16f817b04fa0a8421282990a7a0994079837d021a134407d82370a1515ce000800b000e004c20d841f0832105c1d383b107ca011412f826704e20e8c1d2825d04c2058c145828f02d205b40b8829d02ee05fc0c3818f032e0acc2b581a5036e0aec0df81ad038e06d40e781bd05ae07140f0857305c20a0c221827c8b0300040058009002a003c0038013084e0e9c1d883e50ada057c1438581090a125424783f90b0615dc2a88513023604a409045858002002c00180070026001420f8417002e008c022822f07460e94183856d02ba057c18e830f098e13f41e6836106be0cfc25a805b00de012402784b9098a0df411d84c88b070004005800f074e15b40ae815f06ca160421283f90a7a15dc06e851301ce02fa2b4c20f05fa08242b482868ae3002400a80070026107c10082f103f60a0c173848108fe07bc13d826f03ce15ac0f081b705ae06fc0e781c68ad3002400a80070026107c24a8491091e0a0c13d826f0ad215ac0f781b703ce06fc0f081c705ae073a2bfc017006208bc125840f0afe026c0508091012e13e41b0835f096915fe00480150ada05742bf836504ee15c414385810922074416c827a8ae3002400a80070026107c021822d05fe08242b881b7037e0b340e881d905b2078413d81e7090207bc14182e705e607ea2b8c0010016002400a8003001e001c0098005083e106420b83a707620f94013804504be099c138823f07460e9412e826102c60a2c14781690ada057418e81af057a069c0d0819b0326062c0c1817b054215ac137847f07ba0a0c13182f10526081c14c82fd04ca084c1be82270456134427c832f068a140a2b5c0010016001c0098419082e0e9c1d883e5008a097c133827107460e9412e826102c60a2c147816902da05c414e817702fe061c0c78197056615ac15d81a48afb002400a80070026107c021822d0422082c10182f504120a0c17f8495050d15fe000800b0006001c0098005083e105c0118027008a08fc1d183a5060e15b40ae815f063a0c3c2bf806d011a01bc0478049009e014402c80730972131c1be83cd09a21314197823b09920d0c28145758002002c0048015000e004c20d8419082e0e9c1d883e5008a097c133827100860e8c1d2825d04c2058c145828f02d205b40b8829d02ee05fc0c3818f032e15d424a84a3090211fc221828904de09f418182b3041e069410482bb040615ac0fe81b705d206fc0f881c705c2073c0f081d705ae077c13d82df08be07bc14382e705fa07ec10382008aeb00040058009002a000c0038013083e106420b83a707620f94018804504be099c138804307460e941838325045a0974130821102c6082c145828f02d205b40b8829d02ee05fc0c3818f032e0a0c17a82f103fa081c174820d03e207a40f1857505120c0418182150436087c11082270452083c17e820905ee0bcc0fd82e703de079c0f081d903a207240e081b903620afc0d4857d08a6092c208840f081a0a142c0857f072e0a1c248848f04de0acc0d282bb035a15ac0da81b7037a06fc0e28571059a0b5c13b827b06de13822c0c0010016002400a80070026106420b83a707620f94022825f04ce09c41d183a504ba09840b1828b051e05a40b68171053a05dc0bf8187031e065c2b6815d06ca0dec13b8287059a123c0df826f036e0acc2b582bb034915fe00384fb06b613da2bec0010016002400a8003001e001c00980050022106c20c8417074e0ec41f28017008a097c1338271045e0e8c1d2825d04c2058c145828f02d205b40b8829d02ee05fc0c3818f032e15b40ae815f063a15f4238847309221004201846f050e098c137829305660adc0b981a503360a7c15d819302f215ac0c58181036e060c15581bf02f60a9c0e382cd0542073c14c81d704ca077c0f282df03da09f4172843108420bac2bf839706f615bc1da83bb06360c64280815504d609a412283d90772058428b837301fa09dc086844d084a03cc2a0457f806a0104127856d02be0a14228845d0af215bc12d83950afe0a0408e843b025204942a74579800a004400b822f07760d1c18c828104d210ec21e84a90a3a156c0888129024d15be0018005004e08fc2b6815d063a) (ReplayFast.packedGroup 4 0x78c2b882070ad2084c10d821d043e089c2bf858504f615cc1438485092a123c2438483050609bc2b581b7037e071c0e782d703c2079c17081ef04fa0b9c24481fb05e60be414284ad08a611442b1857b01ca0f1c07380bf0a2515ce000800b00120054001800f000e004c00280110836107c20c8417074e0ec41f28017003e009c020804504be099c1388043045e08fc1d183a5045a0974130816305160a3c0b4856d02ba057c18e82ff0ae6082417b826f050a11fc1ee845308a20a0c13182f3052607ec0b982e7053e07bc0bc81e7030207840c482d70322073c0cc81c7033e06fc0d281b7057606bc0d682bd036a069c0de81a1038a066c0e6819305aa062c0ef818303ca0b7c0bd82a703da09f415082e50862108422e829905d615e4132837d0ade133412d839f046e0a04288845b0282157c0a9814c8b0b00040058009002a000c007800700260014008841b083e106420b83a707620f9400b801f004e00d4020804504be099c1388043045e093c11f83a3074a08b412e826102c60a2c14781690ada05740af831d08e211cc24884810802100c143828304c609bc17f82930ad6082417b8173036e0bcc142829f037e07ec2298451038e0b9c0e781ef03ae079c0ef81e103ca0b7c0ec81ed04fa074417284310842072417581c10372))) (q (ReplayFast.packedGroup 3 0x9ec18182d7041e078410482e105e607c40fd81f48ad3002400a84a10ad915c60038013085a15b22bec009002a11d42b6c007002610742ba81df03ca07b413f856d03f20b922bac0010016000c00780070026106420b83a707620f94022825f04ce09c41d183a504ba09840b1828b051e05a40eb81cf038e06fc0db81af0ad60af413781a708060f740d0826303360a4c0c9817303160a7c0c1817902f606041508189053206441328199075e067c13d81a505aa0aec0e681ad038a06f40da456d8002002c0048015001e001c00980110836107c1d38043045a08442b6815f0aea126c23184610afa07f417481f103d2) (q (ReplayFast.packedGroup 2 0x9bc2b581b7037e071c0e7857104fa0b7c0f781f303f215a42c2857305060bc4103857f050e0bfc17e820906060bcc14481fb08c207d413d81f105ae0b840f04573800e004c222856c8b0b002400a84930ad915fe0048015000e004c20d80430afa09bc2b581b7037e071c0e7857104fa15a4231845f0512) (ReplayFast.packedGroup 0 0x480150ada11dc0048015000e004c20d841f008608b42ba81df0afa))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_0 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_0).2 = 0x200002000000000004245008000000080000000020500000011410240 := by rfl
theorem last_0 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200002000000000004245008000000080000000020500000011410240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_0 ok_0
set_option maxRecDepth 65536 in
private def pr_1 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0xa4c0b9829f02f206040c481910332067c0d282bb035a06d40de81c5039a15ac231845f0ae609ec16a81df03ca07b42b781e103b20b5c0e881cf0392071c0e081bf037206dc0d881af057e0af40d481a70ada0684137819b093a11fc23a857103260a24141827f04ca062c18182f305ca0c2c1888183041e07ec0fc82eb054e0b9c17881ef040e0bdc16f820d04fa0c042188421043e1344266825b072a0e5c1dd831905020a14134843b08b211442ad851d024e04a408845738002002c00480150006003c0038013000a0044184841b083a107c20c8417074e0ec41f28017004e00d4020804504be09841338271008608bc127823f074609740b1828b051e05a42bb815d02be0c742ba8263052605cc14f8179030206240c881990ad6118c2388473093e120423b840305120a0c13f826f06060ad410781a704120af42b782f3035e07840fd81b703b20b9c0df81d103de071c0e481cf0382075c0dc81df0362079416f82bf03da09f40d482e508420adc0fc82eb03360bc40c9820705ee062c1068183060205ec153821f05420a64132830b06221344266825b072a0e5c1dd831905020a14134843b08b2114c228854f0a3a049409481108ad700040058009002a000c00780070026001400883090836107420f8419082e0e9c1d883e5002e009c01a8041008a097c130826704e2010c117824f047e0e8c116825d02c60a2c14781690aee05740af831d0aea098c1498173053e05e40c08189032206642b5847108e6124424f848108ee100c143828304fe09bc17f82b50412069c2b782f3057a07840fd81af03b20b9c0db81d103de06fc0e481c70382073c0dc81d70362077c15f81e505be06a40f6827d056e0b94210819b03f20bac0c982f10316081c17b818305fa05ec153821306060a8410f8289053209941be830b099a13441dd83470632096c1d0828104d20a1421d845907b2114c2a7851d024a04a4088456b8002002c00480150006001c009800500220c2420d841d083e106420b83a707620f9400b80270082011412f826104ce09c4021822f047e0e8c116825d02c60a2c14781690aee05740af831d0aea098c1498173053e05e40c08189032206640cf81a5057606b40da81bd038a07342b5856f03c207640e881c9038206e40d882bf035215b4137848f08fe11d4143828304fe0bfc17981fb05ce07bc2b9827b05aa0b5c0ef81cf03ca0b7c0e381ed04fa06fc1728569086210840db81f905d606bc17882bd040e0bdc0d382fd0342084c0cd821f0326062c0c1817b054e0a8414c826506fa0c2c26684d107760d1c18c825b07420a041348285087611641ec855b0a3a049c09481108ae7002400a8003001e11841d7857104c915b6000800b0006003c00380130612106420b83a707620f94022825f04c2099c13883a304ba058c145828f02d215d4131829302e60a7c0bc8181031206440cc82b5056e069c0cd82bd032606bc0c581b7030606fc0bd81c70542073c14c82d704ca0ebc13d456b8002002c0048015000600140088309074e009c0208045008608fc1d1822d042215dc0ae815f063a15d410482f9041e0bfc2b58213050e118410f848f090e159c1be830b09a2096c1d0856d09160a122bac0010016002400a8003001e001c00980110612107420f8419082e0e9c1d883e5002e00c4022825f04c2099c1388043045e0e8c116825d0422058c105828b051e05a40b68171053a05dc0bf8187031e065c2bb815d02be0fc4203841307ba10041f183c704de145415980eb028a06940868153057603ec0a8850b0a12114c1258411081e0f642258575036e06fc0e381cf0ae615e40f081e70ade07bc10482f9041e0bfc2b5828504260a1c1d08391044e1254249848709f20a0c13f856306c60bd417384ab05da0a022bcc0010012000c0078007000a0c2400b8045045e0c1c192857702ba0c3c0ec82d703a20b4413d82cd04f20dbc1b883af06da09dc26e806900ee01bc047804700aa01fc04084b706ae139c19d8341067a12d418c84bc8ae7002400a845f0ae609ec2b781e105ad15d6000800b0006001c00983090832105c1d383b107ca011412f826104ce09c41d1825d02c60a2c147816902da05c414e857702be06bc16182bd0aea069c15282b5030206640c881888ae7010c11682110aee057410482f9041e0a1410982270ae515de0ad81588aeb004400b8045045e0f8c1e3851501d6043407d850b0a1210341ec8273065209a22b9c007072e0dec27d835b09ed15be0f381ef000e004c20d841d083e080c0fe856f03e20b8413e842d088609fc14182e705e607ea2b8c0010016002400a8003001e001c0098309083a107c20c8417074e0ec41f2804504be0984133827100860e8c12e816305160a3c0b4849d08fe11d420183dd05120a0c13f826306060a4c107829904120a84179817b03f6060c173818b03de064c0f3819b03c206840d382bd035e06dc0df81c7039e075c16b81df04f6079422f856903d915be0038013083a107c0fa82e903f609fc1798445050515b6000800b001200540078011074e121424784830ac603940a880e702a602fc0a2851307e2101c1e385148ad7002400a8043045a083c17f8303050e12941444569801200540038013083a107c021848f093a11fc23a828705120a0c13f830305ca0bf40fc820705e1) (q (ReplayFast.packedGroup 3 0x97c130826704e2010c11f83a3045a0974108816304160a2c14781690aee05740af831d0aea098c1498173053e05e40c08189032206642b5846308be15cc13d856f04120be410782130606087c14484a309421274141827f04de144c2b382f5056a02fc090830b0622069c0738129099a134415e80e302360d1c12d8397035e154414281b708a6114422e81bf0abe071c22d81cf05020b5c17681e105ce07bc0f3456f8002002c00480150006001c009800500220c2420d841d083e106420b83a707620f9400b80270082011412f826104ce09c4021822f047e0e8c12e816305160a3c0b4857702ba057c18e857504c6) (ReplayFast.packedGroup 1 0x2002c00480150006003c0038013000a0c2420e841f0832105c21383a707620f940138041008a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_1 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_1).2 = 0x200002000000000004245008000000080000000020500000011810240 := by rfl
theorem last_1 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200002000000000004245008000000080000000020500000011810240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_1 ok_1
set_option maxRecDepth 65536 in
private def pr_2 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x82c145828f02d215ec0ae815f063a0c3c218842d0886108413f828305ea07f417481f103d2078c2be849f0802100c144826304de0c0c149820f02e6082414f82f302f207ec0c082e7031207bc0c881e70332078415a81d9034e074415e81c9035e07040db81b9037e06c40e382bf039e0b440d481d704f20adc0ef819b055e07940c9826d03da062c15583570ad2060c0fc82eb02f60a9c17882a1040e0bdc14c820d04ca0c041908217043a089c26584c9078a0cd419b833f04d2055413583d9048a0f0c0b0851706ea036408880e70252030406381270a5214841db84c1068e0a0421d843d0ab6096c25484fd050915f6000800b0006003c00380130022106420b83a707620f941d483b307a2011412f826704e20e8c1d2825d04c2058c145828f02d205b40b8829d02ee05fc0c3818f032e15ec0ae815f04f60b640e881c9038206e40d882bf035215f417381ef03ce078416b81cf038e06fc0db81af057a069c0d0819b0326062c0c1856d04ca160c13683210b0a161c14f81730526098c1f8840708260f741f183c704de145415982b501ae03ac09181a50332039c08681290576064406180fd0202044c161818903020a942c4832904d20f6428d844f0a4a0f34291458980160ea41f482730846102c206852c8b0f00040058009002a001c0098005002210641f283d107f6009c0208271008608fc2bd815d063a05e4153818103120aac0c88199033e0ad40d2826f057612740d68289036a0c0c0de820f038a08240e682cf05e60b5413c81df06ae07940f6856903f20bac178820705ee0834180821d043e13242698335066e096c1ca839704d209ac14083c3087615fa2c2c00100160054001800f000e004c0028011082e0e9c1d883a907560ecc022825f04ce0e8c1d2825d04c2058c145828f02d215ec0af83bb06360c642c0818103120aac0c8826b03320ad4137846b07ba11941318521052603040b980e7053e0364153826907b2145a2c0c0010016001c0098011082e0e9c1d883a90766011412f826707460e9412e826102c60a2c147816902da05c414e857b02be05e4152829f04d205cc1ec8517052603f4131810d07e2101c20983e3078e03ac28a45838002002c001800f000e004c20b83a70762011412f826707460e9412e826102c60a2c147816902da05c414e817702fe061c0c782ad055e0ad40c8826f03120f740c0826302f20a4c14f81728adb000400580070026105c1d383b1008a097c13383a3074a0974130816305160a3c0b4816d052e15b414f819902f206440c481808afb00040058009002a000c002801107520f4401f804500860e8c1d2822d042215ec0ae81fb05da0bcc10482f9041e084c181821d043e089c144849d04de0adc2be83bb068e0c6c18c8281087612c42bf839704b20dec2c18191055e09b41b3858109fa0c841b084b9096a0124037805a8b07000400580070026105c1d383b1008a097c13383a3074a0974130816305160a3c0b4816d02e20a740bb817f03120aa40c0826b054a12642bc855d022204a40934581800e0f441b384fd067e13222bfc57b02be0a14229845108ba116c2ad855f024e04a408e457d8002002c00780070026001420b83a707620f440138041008a097c133823f07460e9412e826102c60a2c14781690af605740af831d0afa098c2b38513052602fc0b980e7053e038c0bc818103120644157826d0642134c12d8395072e0a04142845308a2117422d855e8afb00040058003000a00440138035008a093c11f83a3074a15ec0ae815f063a0fc4203841307c60f1c28a80eb021a041c2be84cf09a60c4c25c84bb009201bc02e457d806a0104127825b072a0e5c14082850876114c2a4457b82b605622bcc00b000a00441d483b307760d1c18c828104d210f428c45778012005400380130836107c021822d0926128423b8445085a0a24141827d08c61184143827b05fe0b5c10481e105e60b840fd81f503e115d60048015000e004c20d841d083e010c1818301041e0bf410e82230412080c0fe857103de15cc13f849308ee11142168287050609f422f82f304f607ec16b81f503c207c417045738012005400380130836107c17482e703e207ec1798283092a1204221828704fa117c170827b03c20b5a2b8c00100160024001800f000e004c008841b0832105c1d383b107ca0ea41f483d107f600c4022825f04ce09c41d183a504ba09840b1828b051e05a40f382df03c209f40ec82d703a20b440e48279038206e40d882c5057e06a415b819b055e064c136818b06ae060c0bd82a105320a4c13183f1080e104c200827b06e20db427184e506760cf412582730992108c20583230a5a05540808159021a057c07583e3078e14522b7c009002a000c00780070026107420f8043091e127423f847508060a0c13f856f050e118c22f828904f60c0c16b820f03c208240f382f303de07ec173456f80120054021822d05fe0bf4104830305e60a240fd846105ce09ec0f782d703ce07822b6c0010016000c00780070026105c1d383b1008a097c13383a3074a0974130816305160a3c0b481a1056a066c137819307ba062c1318183052605ec15082988ad7001c009841b083a107c10082f103f60a0c221844504fa09fc16f82e703dd15a60038013083610740f982e503de09fc16f842d04f9) (ReplayFast.packedGroup 6 0x8b42be85890b0a0a0c2a882f30236082409482ff02420a1c24885128b0b002400a8043045a15f424a8481050e09ec17f82d70412078410182e103fa0ba40f845898002002c00480150006003c00380130022107421383b107ca010c116857b02be15f41f88407082610041f183c70a2a09ec06b82d701ce078406782e103e207d40fd858d060615dc13f855105d212540fe828704060bfc104458d801200540038013083e15f410782fd04120a1c17984950505160e000800b00120054001800f000e004c008841b083a107c20c8417084e0e9c1d883e507560ecc1e8804504be099c13883a3074a0974130816305160a3c0b4816d02e20a740bb817f030e063c0cb819d03460ae40d581b30376070c0e5857d039e071c0df81b7035e0af40d381a10ada160c0cd826504da064c1be838d0316060c2c0827b05a607742c6827d05ba07b42c4826f08d6123c23f847507ba1194143828304fe154413182e501ea0a4c0fc810d02e60bc407f829f040e05e415382fd0302084c155821d09920cd419b826904d60f0c29045898002002c0038013000a004420c8417074e0ec41f283a907d20f440108037008a097c133827107460e9412e826102c60a2c147816902da05c414e817702fe061c0c781970af605740af830f05660ad40d28199057606441618189030205e4152829f02e60a4c13183f1080e104c1f183c70a2a03ac08680fb01fa04040848589066a0c6411c8329099209cc028840b081a01bc298805f04a212f22c6c0070026004420e841f0af6057c218842d0886108413f82830b0a16322c0c0010016000c00780070026105c1d383b1008a097c13383a3074a0974130816305160a3c0b484010806098c1378293056a05cc0cc829f032205e40c481808b1b000400580150006003c0038013000a004420b83a70762009c020804504be099c11f83a3074a0974130816305160a3c0b4857b02ba057c18e857d04f616340c08179053e05cc149826307e2101c20983dd07c60f1c28a826f01ae05142c080e702a60144068815100de1584031848909a6096c2b1458d8002002c00480150006003c0038013000a004420c8417074e0ec41f283d1004e0104022825f04ce09c4021823f07460e94116825d04c2058c145828f02d215ec0ae831d0afa062415581910332067c15a81a504de0aec24783dd035a0a1c13181b505fe0a4c0de820902e60714179829f039a0a9c16a81df03ca07b417281f905d615ac10382f705fa084c10e821f0992134c19a833704b60e841cf826904d60a041e1843b0afd162e000800b00120054001800f000e004c008841d083e106420b83a707620f941e8804504be099c138804307460e94116825d04c208440b1820b05160a3c0b4857b02be15f427f807b0176023c05e8083015a12e42c5842d0886108413f828305ea07f42c681cf038e06fc0db81af057a069c0d0858304da0c842c0826f091e127420183dd050e0a2413d826306060a4c17e8173040e0a7c178817903f20604172818903da06440f2819903be067c16a81a5039a0aec0e281ad037a06d22c0c0010016001c00980110832105c1d383b107ca0f441fd804504be099c13883a3074a0974130816305160a3c0b4816d02e20a740bb817f030e063c0cb82b3056a06940cc82bb032206b40c482a9036a06040de82a5038a0b3c13c835709920cd419b82690b020f0c135458d80120054021822d0afa075c0ef81e503da0b940fc856b040e161c1818289093e129413d828705ae0bfc0f0820903ce0bcc0f781fb05cd161e00480150afa083c17e8209050e15cc24881ef04f6079c0f082d68b17001c009841b04fa162c0eb858703be07b40f2457d8012005400380130836118c22f857d04fa162c0eb858703be07b40f2458b8002002c00480150006003c0038013083a107c20c83e507a209c402181cf038e06fc0db81af057a069c0d0856d0b06099413683210b1606040c481910332067c15a81a504de0aec24e847f08ea100c0d68289050609fc13d81b5060606f410781c50412073417982d503f6077c17381ef05bd162e000800b0006003c00380130022106420b83a707620f941e883fb006a011412f826704e2093c1d183a504ba09840b1828b051e05a40b68171053a05dc0bf8187031e065c0ce81a3057206ac0d981bb0386072c2bd815f02f20a9414f81730526098c1f8840708260f7420083e3078e1454137827b01d60acc169810d034a077407d80fd020e042415d82dd035a0b0c0f681b5037a07140e682cf05aa09e40ef83570ad207e42b58207041a162419a8329099209cc10e840b081a0c042a38549095e0a222c4c00b000e004c008842707520ecc01b857b02be09a41ec83cb0a36145c2878251086e114c20685568b0f002400a80070026107420f804303ae077c16f856903de07e42b582070b0e0a0c2518445051209fc181820f05fa082410181fd0ae5161e0038013083a010c116821104160bd40fe858704f60b5c0f082e103e207d417481fb04fe0bcc2bb82090606083a2c3c009002a001c009841d0086127c23b828904fe0c0c10782fd041215ca2bec0010016002400a8003001e001c00980050022107420f8419082e0e9c1d883e507520eac1d983d107f6009c020804504be099c1388043047e0e8c1d28305045a0974130821102c6)) (q (ReplayFast.packedGroup 4 0x6fc0c081c703120aac168819104f20abc1c7838504da132419a8337068609a413585030786096c1d0839f050210ec2bf457d8002002c0048015000e004c002801108320f94013804104e2010c11f822d042215ec0ae815f063a15f41438485094a124424184890aea162c13d858705ae0b6410981e103a2087c11281e7039207bc0e082e70ae606e417682f903620afc0d482b70336064c0c581830af20fc420383c70a2a05140a981510ac6096c25684ab050a0a041b1838b068e13bc27984d307da0dfc0b08155048915e6000800b001e001c0098005082e0e9c1d880270082011412f8267047e0e8c1d2825d04c2058c145828f02d215ec0ae831d0afa098c2b3851305260df405f817301ce0a7c06c80e5054e158c2bc825b09a515d6000800b00120054001800f000e004c20c8417074e0ec41f2804504be099c13883a3074a0974130816305160a3c0b4816d08c20ebc1448265052e15b414f81a702f20af40c081af031206dc0c881bf0aea071a2bbc009002a001c009841b083a010c2be827d05be07bc2bb830305fa163414381fb09260b9c13f4577801200540038013083a107c021822d0afa15dc13f82e703f61624230828909461294141828705e60bfc10445898002002c0048015001e001c009841f084e0e9c1d883e50086) (q (ReplayFast.packedGroup 3 0x82c145828f02d205b42bd815f03ae077c0f281ed0ad207e42b58207041a15bc1378577086210b4221842104fe0a0c17a81fd05d207c40f481e30afa0bfc17e820905ee084c179821d044608ac0fd82eb05ce07bc0f381e103b20b5c0e881c9038206e40d882bf03520adc0cd81930316060c0bd82a10b020ebc13282970ada0a7c0d38179057a06040d78189036e06440df8571038d1606000800b00120054001800f000e004c0088419082e0e9c1d883e507a20fec020804504be099c13883a3074a0974130816305160a3c0b4858b04f6126c200858104c6069c14982bd02e60a640d7829f04ca06dc0bc82a706fa) (ReplayFast.packedGroup 2 0x40058009002a000c0078007002610641f282710af6073c0e381bf036e06bc15e81a70ada09941d7858b0936160a2bdc0010016000c00780070026004420e841f0832105c1d383b107ca011412f826704e2010c1d183a5045a0974130821102c6))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_2 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_2).2 = 0x200002000000000004285008000000080000000020500000011410240 := by rfl
theorem last_2 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200002000000000004285008000000080000000020500000011410240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_2 ok_2
set_option maxRecDepth 65536 in
private def pr_3 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x1d0469)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_3 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_3).2 = 0x80000000000000000000000000000000800000 := by rfl
theorem last_3 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000000000000000000000000000000800000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_3 ok_3
set_option maxRecDepth 65536 in
private def pr_4 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x9a40b883cb07b20a4413183f1080e104c1f183c70a2a03ac08680fb01fa0424284850f0766114c28b851b086e09442ab457b8002002c001800f000e004c008841d083e105c1d383b1002e01141338043045e0e8c1d2830d045a0974130821102c6082c0b2828d02ce05ac0b7829b0ae605740af842d0886108413f828305ea07f417481f103d2078c2bd8197031e061c0bf817705460a74134817107b20a4413183f1080e104c1ee83e3078e145406b80eb0246039c0868129018603ec07e81130a120f441d9851b089e14941e685228af700040058009002a000c0078007002600140088317083a107c20c841707ca009c022827104e6010c11f83a3074a0c14183857302ba057c18e830f033a068c15c82c1036a06f40e281cd0aea15ec2b883af062a15dc0f081e703de15a4104820f04260c0c10b821b043e0a2426684cf094a0c8418f828707360e7426084c7076e12fc1e684c50132028404945778002002c00480150006003c0038013000a004418b841d083e106420b83e5004e01141388273047e0e8c1d28305060e15cc0ae815f063a0c3c2bb82890afe09ec2488403050e09bc15981a505760b0c0db81bf038e073c0eb81df03ca07b42b68207041a0c0410b821b043e13342678321063e0e6c1ce84c1098e0edc25f83cd098a026405080928aff00040058009002a003c0038013000a0c5c20e841f0832105c1f28027008a09c4139823f07460e9418283070ae6057418e830f05aa0b5c0ef81cf03ca071c0f681bf0ada06dc10382c3041a0aec18081a5042e086c10f82b3099a133c1378321063e123c2338465050e0e6c1ce84c1098e12fc26280990142024a2b8c0010016002400a80070026004420c8417074e0ec41f28017008a099c1388273045e0e8c1d2830d04ba09840b18165051a059c0b5857302ba057c13282950ad60a740d282bb058606dc0df81c7039e15f4107820905e607ec17381ef03ce07840ec82d703a207240e081b9058a0af40d3857104f6117c1438485091e120c244826f056a06640c88189030205e4152829f04d20a5c1ec829104c60fc420383c70a2a035c075812301ce043409480c301f6044c284852507a20f34291457d8002002c0048015000e004c0088419074e0f9400b8031008a09c41398043045e0e8c1d2830d045a08442b9815d02be084c18182270512127c24e84a504de0a1c22f85770ace09ec0f083f1080e104c1f183c705b2079c28a81d105a207bc07581c90ad204340e082f901f606e416282bd034e0ad40cc819103120604152826907b2143c229824b08220a1413c839706f60da427d457b8002002c0048015000e004c0088419082e0e9c1d883e5002e0114133827104e608bc1d183a5061a0974130816302ca0a340b3816b0ae605740af846308c20a1c2428491091e120c244827b04de0b6415981d1034a072415d81c1058606e40db82c5037e0af40e381a7039e0ad416b819903c206440f3818903de06042b48209041e084c10f857904ca159c14a83f1080e0f1c14e8515054a035c075812304d2039c086812907b2030c07d81130a4a14241e683d10a4515e60028317004e08fc2b9815d063a0c541be84cc8aeb00040058009002a000c00780070026001418b841907ca009c1388273008608fc116857302ba0c7417f820905e607ec17381ef03ce07840ec81d1039207040dc82c5057a069c2ba84610af2073c0e381bf036e0b0c15d81a5056615ac137826508060c541be827b099a0b5410f81df0426079417e81ed040e15b22bcc005062e009c11f857302ba0c740eb82d703be09ec0f2857103da09942b6831506fa081c26682fd043e084a2bac0010016000c0078007002610641f2827104e6010c2ba8265075e15dc144830305fa081c17881f905ca07b40f281df03ae0b540e7827b038e100c0df826f036e0acc16182bb034915de000800b00120054003801308320f941388273093e127413d826f05ae0acc0e781a5038e0aec0df81b7058515d6000800b0012005400180070026004420c8417074e0ec41f2801700620114133827104e6010c11783a3074a0c1c192830d04ba09840b18165051a059c0b5857302be0a542b58571053a069415d82c3036e06fc0e382cd039e075c16b81df04f607941b7836d03da15b410382fd04260c0c1108289093a09bc15a8199032206240c08179054a0a7c134829707b20a4413183f1080e104c1f183c70a2a03ac08680fb0a1e092c20784dd04ed15ce0ad81588ae300040058003001e001c0098417074e0ec4022826707460e9412e826102c6059414681670802100c131826f05220ad414b8199053e06440bc8189030115be0048015000e004c20d841f008608b424984a108ee1114216828304fa15bc181828908c61184143827b05fe0b5c10481e105e60b840fd81f503e115be0048015041e0bf4104828705e6117c0fd827b03ea0b5c0f882e103c115b600380130836107420f820103f615b413f8445085a0a0c13e82f105be07e40f981ee8adb001c009841b083e0b9c17281ef03f20b7c178827d08860a0a2b5c0010016000c00780070026105c1d383b1008a099c1d183a504ba09840b18165051a059c0cf82b3033209bc0c883dd0312098c0c0829102f20a7c14b4569800e004c20d841f05ce0ba40fd81f105e60b84141844304f9) (ReplayFast.packedGroup 4 0x974130816302ca0a340b3816b0af609f42b8817f030e063c0cb819d03460ae416081b5037a07140e681d503ba0b740f6857704ca0a542b5829d034a0aec16181b7037e071c0e781d703be0b7c2b681ef040e15bc13f82e703f615cc2bf81fd05d207c40f482e103c607842be82d7041e08241798283092a1204143845f04f515ce000800b0012005400380130022109c1d383b107ca01141d183a50ae6057c2bd846308c20a1c24284950922123c24185510ace033c1f88407078e039c06b85148aef00040058009002a000c00780070026106c20e841f08320f9413882730af609f42b8817f030e063c0cb819d03460ae416081b5037a07140e683af062a15dc2318579050e087c24a84930922084c141827f04f6083c16a820903be0bcc16f81fb05ce07ba2bbc0010016002400a80070026106c20e841f08320f941388273008615ec13e857102fe061c0c78197033a068c15c82c1036a06f40e281cd0aee078417081f103ea07ec2bf81fd05d209fc250844505120a0c18182f3041e08222bfc009002a001c009841f008608b4108820b04060bd41048283041e128c18182888ae3000400580070026004420b8427074e0ec400b8037008a099c11783a3074a0c3412e826102c60594146816702d605bc14d857302be15ec0bb82a3053a)) (q (ReplayFast.packedGroup 3 0x7f42b9826f0566069415d82c3036e06fc0e381cf03ae15ac0ef846105be15b40f782070ade09fc2ba85690506078424082d704f515ce000800b001200540038013083a107c20c83e504e209cc2b8817f030e063c0cb819d03460ae416081b5037a07140e6857708fe11d4141857504fd15ae000800b0012005400380130836107420f841907ca09c413980430af609f42b8817f030e063c0cb819d03460ae416081b5037a07140e681d503ba0b740f6857703ae077c2b682070ade0bf413f83030aea0a2425182828aef00040058009002a001c009841b083a107c20c8417074e0ec41f2804504ce09c413983a3074a) (q (ReplayFast.packedGroup 1 0x106c20e841f08320f941388273008608b42bd827d0ae205fc0c3818f032e06740d182b9058206d40de81c5039a07540ee82dd03da15dc17f82090406) (ReplayFast.packedGroup 0 0x10016002400a80070026))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_4 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_4).2 = 0x200002100000000004204008000000080000001020500000011020200 := by rfl
theorem last_4 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200002100000000004204008000000080000001020500000011020200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_4 ok_4
set_option maxRecDepth 65536 in
private def pr_5 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x3270089)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_5 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_5).2 = 0x8000000000000002000000000000020200 := by rfl
theorem last_5 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000000002000000000000020200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_5 ok_5
set_option maxRecDepth 65536 in
private def pr_6 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x81c0da82f1037a07e40e281f3039a07bc16a82df03bd161e00480150006003c0038013083e161c24e847f080615a4144828304f6087c169830103ba083416e820703da0bc40fc82e48b0f00040058009002a001c009841f08320f94138826f0566069415d81ad036a06f40e281cd03aa077416e81ed0b0e12042b98283043e15d22c3c0010016002400a800f000e004c21383a707620f9402283a3074a09ec289856705aa04840ef812905be046c0f782e703f60804103820d0b0a0c042bb8289094215422c2c2170436087c2c245738002002c0048015001e001c0098005062e109c1d883e50816103400f8027006a0104127823f0af6057418e847108e6120423b8551019e039c06f85730a8e096c11b84ce8b0b00040058009000e004c0028011062e107420f8417004e011411f83a3074a0c14183857b02ba057c18e830f062a133c266839d07360c8418f84c709820f341db84c5097e024c05080988ad300040058009002a000c0078007002600140088317083e106420b83b107ca102c0138041008a099c1388043047e0c342bd815d063a127423f840305120a0c13d856906060b4c073820f03ba038410482dd05e607b40fd82e505ce07e417581ef05e20b7c17b81df05aa07340e281bd036a06b415d81a5033e06640c88189030205e4152829f04d20a5c1328315099e096c1cb8395050a0a0422a8441086e156a2c1c0010016002400a8003001e001c009800500220c5c20e841f0832105c1d383b107ca009c022826704e2010c11f83a3074a0c14183830d045a0974130821102c6082c0b2828d02ce15ec0ae815f063a0c3c2188423085a110c210827f05060bd42be82690b02098c1488171053a0a940c08189032206642b7845f0b061274201846708ca0a2413d8303041e082417981fb05ce07bc0f381e105ae073c0e381bf036e06bc15e81a70342066c0c9818b03060a9c14f829704ca0c5426784cd073a0e6c190831f098e130426284bf0126028404c45838002002c0048015000e004c00283170832105c1d883e5004a009c020804504ce09c4021823f060e15ec0ae815f063a0c3c13782b5034e0af40d781b7037e071c0e781d703be07940f682e503f20bc42c1849f05120c0c107820905ee0bcc0fd82e703de079c0f081d903a207240e081b903620afc0d482b703360abc0c9818b0556060c153829f052e099418a84cf099a096c1cb839d047a0c8418f8573050a131c136826b01be11441e683d107a6039c06285268b070004005800f000a0c5c1d383eb081610340138045047e0e8c1d2857b02ba0c7413d85130ace0b5c05f831503c2039c26781e701b60e540f7852f05ce10fc17682808adf15fc2b7826e8b03002c00883eb081610342bd815f07e2101c20983e3078e1454075810d01f6040428583e90a5915be000800b0012005400780070026001418b8419082e0e9c1d883e507d6102c206801f004e01141338271008608fc1d183a5045a0974130816302ca0a340b3857b02ba057c18e8263052205c414e82a5030206240c88199056a069c15e81af036e06fc0e381cf03ae077c0f281ed05ca07e417882070ade127c2528513050e02fc17f80e704120bdc06a80db05e614bc29682eb087e115c1f48281050a0e4c26782370a220f54285456f8002002c00480150006003c0028011062e0e9c1f5840b081a007c01380350082010c127823f0af605740af831d05120c0c10782fd04120a1c17984850922122424181fb0a260b9c05f80e903de039c08681e701b6037c072810503c214bc296856f05ae0fdc1fe825b04f6133c1b882370a8a151a2bfc0010016002400a8003001e001c0098419082e0e9c1d883e5008a099c138804307460e9412e826102c605941468167091e127420183dd050e0a24131830305220bf40b88207053a0bc415281f903020b940c481ed032207940cc81df033e075c0d281cf0576071c0d681bf036a06dc0de81af038a0af40e681a705aa068413d819b075e064c132818b052e060c153829e8afb002c003801308360fac205840d008a0c342bd815d02be10a41ec852f020204c40a3810d027a054c07b81350292154c28d8449076614322bdc15b02b115e60048015041a0bf41808287094a0a222b8c0010016002400a8007002610641f2827108fe15c413781dd056607540d281cd057607140d681bd036915ae000800b001e001c0098419084e0e9c1d883e50816103401a8271049e0bbc102856b04de0acc0d282bb035a06d40de81c5039a07540ee857105ba15440f680cf023615d417280e7025207e406f812105e2144c1038407082608342a38549060212bc1444577801200540038013083610742518443088a0a2413e827f06020b7c10681ef040e0b9c10081fa8aeb002400a80070026107424f8477051209fc18082e5041a07e410382f08ae70054007840b081a00d4127847108e6153a2b8c009002a001c009841b083a12542518443088a0a1c144827d04fe0c0416e82fb03da081417281ff03f115be0038013083a107c219842d0886158c13f8283050e0b9417e81f9040e0bc22b6c0110816103401a824f07e2101c1f18413078e14542a480eb021a041a2b5c009002a123c24e828705120c0417d45698002002c0048015001e001c0098427074e0ec41f280bf019e144c23f84750aa1) (q (ReplayFast.packedGroup 6 0xf94013804504ce09c4021823f07460e94116825d04c2058c0b2828d02ce15ec0ae831d0b0e118c230856f04f6098c1488171053a05dc0bf8187031e065c0ce81a3057206ac0d981bb0386072c16981dd05ba07b417281f90ad2123c23f828705060bfc1788209040e0bcc17e81fb04260b9c10f81ef05be077c16a81cd038a06f40da81ad057606940cf8199032206240c08179053e0a5c132831506fa13322b4c0010016002400a80070026001418b8419074e0f94013804504e208fc1d183a50af6057418e858708c611842b7827b04de159c159831506fa069426682bb043e06b410981b5037a07140e682d503be0b7c0f782e703f608042b482068adf00040058009002a000c00780070026004420d841d083e106420b83a707620f94022826704e2010c1d183a5061a08b412e826102c6059414681670af6057c2c384630922120423b840108060a1c141827f04c609bc17f8291041205c4179829d03f605dc173817f03de061c0f3818f03c2065c0ec82b303a206940e482bb038206b40dc81b5036206f415f81c50352073415b81d5033607740c9818b030615bc13483cb0afa09f42b982dd043e07b410982e505fa07e410382f08afb004421884230af915be000800b000e004c00283170832105c1d883e5004e099c138823f0af6057418e8587054a0a9c0c0829f03120a5c0c8826503320c541be82b5099a069c10f82bd042606bc17e81b7040e06fc17881c703f2073c17281d703da07940ef45878002002c00480150006003c00380130022107420f8419082e0e9c1d883e5008a099c13883a3074a0c3412e826102c6059414681670af6057c2c38431084610b422184210b0209fc141857d04c609a41488171053a0a940c08189032206640cf81a5057606b40da81bd038a07342b7845f0b061614201857504de07b415a81e5034e077c15e81d7035e073c0db81c7037d1616004801504f60b542c281df093a079414481ed06020b9410681f9040e0bc22c1c2170436087c2c145858002002c003801308320e9c1f2804504e20e8c1d2826f0ace0ad42c281a704260af410781af041206dc17981bf03f6071c17381cf03de0b5c0f381e08adf0024001800f000e004c20e841f0ade15fc031821f04de01bc10980570af213fc10383ff05e215dc0fc81df05ca07b40f245878002002c0048015000e004c20d841d083e106420b83a707620f94022826704e2010c1d183a504ba09840b18165051a059c13e85870ae2098c1488171053a05dc0bf8187031e065c0ce81a3057206ac0d981bb0386072c0e981db05b607ac2b5827f0926128423b8475088a0a1c144826f05060c0c15982fd034a081c15d82f1035a07e40da81f3037a07bc0e282df039a077c2bb456b8002002c00480150006003c0038013083e106420b83b107ca099c138804305c607dc2b58589091e127423f828705120a0c18182fd040e0bc40fc82e503da0b740ee81d505a6073413d81c5075e06f413281b5052e06b414f82bb02f206940c0819f031206640c845898002002c003801308320f94138826f056616240d281cd057607140d681bd036915ae0048015000e004c20f848108ee15cc141821f0ad51626000800b0012005400780070026109c1d383b107ca010c28981210252046c2bb81df05be07bc17381fb0402081c2b483030512128c25085508ad3002400a80070026107c10782fd04120a1c1798495050515de000800b0006003c00380130832105c1d883e504ce09c40eb82d5039e09ec0e383af037e09940db8297035e0a7c15e8179034e060415a8189033206422b8c00100160054001800f000e004c0028011062e107420c8417084e0e9c1d883e507d6102c2068027005a00cc01a80370082011413382710086093c11f83a3074a0c3412e826102c60594146816702d605bc14d857b02ba057c18e83f1080e104c1ee840107c60f1c2b6858104de145412d80d701d6039c08680cb019a033c07d8101020e0424287850b0a8e0f6422883db07f60fa41d5824d095e09a429882890a8a0a8c12885550606091c0bf84ab094e14e40c3828708f20fcc0c782fd04fe15440b08197040e09142b8820102aa087c0fd84d305ce0c8c0f7826d05be0ab40ef82b503ae069c0e782bd038e06bc0df81b68b0f00040058009002a000c0078007002600140088317083a106420b8427074e0ec41f283eb08161034013802d006600d4020804504ce09c4021824f047e0e8c1d2830d04ba09840b18165051a059c0b5816f053615ec0ae815f063a123422f858707e2101c20983dd08020f8c1e3856d0b0209bc13d851504b6035c07580e7021a032c06680cf01f60404083810b0a1e142c2a383d908a20f6c1fd83e90756093425782690a620a242b285450546129c181824702fe083c29c8187041211e41f9818f040609fc2a88161032e07f41748245056607c40aa81a505c20aec0f081ad05ae06d40e781bd038e07140df81cd036e0b540d781df057a15dc0d3821f056a134c156832304d9161e000800b001200540038013083a107c20c8417074e0ec41f2804504ce09c41d183a504ba09840b18165051a059c131829102e20a740bb817f030e063c0cb819d03460ae40d581b30376070c0e5858704fe128423b8475088a0a2413d826f0ace0a0c1598585034a0c0415d820d035a) (ReplayFast.packedGroup 4 0x15f42c0828304d2098c17a829103fa05c4174829d03e20a940f4818103c6062416c819103a206640e4819f034a0aec0d681b5037a07140e682d503be07940f682e503f20bc4103856d091e0a1c17f82fd0412084c179821f03f60b9c0f781e703c20b5c0e781c7037e06dc0d782bd034e06840cd81930316060c153829f052e099418a837d099915b6000800b00120054007800700260014008831708320e9c1f283eb081610340138041008a09c411f83a3074a15ec0ae815f063a161c24d846308c215bc13785130ace0ad405f8143062a0df40d380e702a6133415e80db01ca053c031821f035e14bc296856100de084c0db844f08ae0fdc242848300b2083c164856304ea0bdc12d838907060a141c885028ad300040058009002a001c009800500220c5c20d841d084e0fac205840d004e00b40198035006e00ec0208045049e08fc182857b02ba057c18e830f0b0e126c231856f04fa15a41f8840708260f8c1e3856d0b02145412d80d701d604dc073810d027a032c06680fb0202041c084812f0a1e142c2a383d707b211441fd83e9075609342a28531048e09442aa82550882129c29c83f302c209140aa815706fe10e4269851f010a0edc047807100f213a426045698002002c0048015000e004c0028317083e106420b83a70762))) (q (ReplayFast.packedGroup 3 0x40058009002a001c0098005062e106c20e841f0832105c1d383b107ca009c022826704e208fc1d183a504ba09840b18165051a059c2bd815d063a161c23184610ade09ec2b4827f092611d4222842d050e09bc141827d04c6159c148831506fa05c4266829d043e05dc109817f05fa061c103818f05e2065c0fc82b303e606940f782bb05be06b40ef81b505aa06f40e681c48ad300040058009002a001c009800500220c5c20f8419082e0e9c1d883e5004e01141338271008608fc1d183a5061a08b412e82610422058c1058165051a059c2bd815d02be0c742c3846308c215bc13d85690862108c21684430842) (q (ReplayFast.packedGroup 1 0x161c24d856f0ad209fc23e84790afa0fc4203841307c60f1c28a80d701d6039c08680cb019a03ec083850b0a8e0fec1f483ab049a151412385388afb) (ReplayFast.packedGroup 0 0x2c0048015000e004c008841d07d6102c206802d006600d4127857b02be))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_6 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_6).2 = 0x200002200000000004204008000000080000001020500000011020200 := by rfl
theorem last_6 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200002200000000004204008000000080000001020500000011020200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_6 ok_6
set_option maxRecDepth 65536 in
private def pr_7 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x290481)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_7 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_7).2 = 0x200000000000000000000000000000002000000000000000000 := by rfl
theorem last_7 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200000000000000000000000000000002000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_7 ok_7
set_option maxRecDepth 65536 in
private def pr_8 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0xb1415e81a7056a06640c88189030215f42428495090e120c14182f10ae615fc2b580d701d60514073810d02a6033c07c80fb02a215442838505091210d41dd83c10756158c0ab850b04b612b4122824b02c215d41078213043e134c267837d097612e402e806f009115d6002820905ee0bcc14282eb07220a041a88363071613cc27c809d0142025a2bfc0010016003c0038013000a004420b8427074e0ec41f283ad07de10142048019004e01040228267047e0e8c1d2825d04c2058c0b2828d02ce15bc0ae815f063a098c2898567052202fc090837d02e2039c094829d01a6039408d8177054a141c282855102fe0ef41dd83c104621224154826904d6158c1c3833304b6130c269804d00de018a2b9c0010016003c0038013000a004420b83a707620eb41f78405081200640138041008a099c11f83a3074a0974130816302ca0a340b3856f02ba057c18e8449078e098c2898567052202fc1be817101ce0a7406980e502ee0a9428385050ac605fc1de83bb078208c412d82a904d209ac26983870666018c261806f009915f6000800b002a003c0038013000a004420d8417074e0ec41d683ef080a102400c804504ce0e8c1d2825d04c2058c0b2828d02ce15bc0af82870afa0f1c13185130ace0a4405f814306fa05c40738153053a034c0a78177054a141c282856102fe0ef41dd83c10462110c154826904d609f41c3833305be130c0f7821905ce084c0fd82fd040e08022bec001001600540038013000a004420d8419082e0e9c1d883e5075a0fbc2028409004e0114133827104e608fc1d183a504ba09840b18165051a059c0b5856f02ba057c18e857d0ac2110c13e82df05c207bc0f082e705ae07ec17681cf0402071c10381bf05fa06dc10982c3043e0aec0d282b3032e063c0c3817f02ee0a740b8829505220994131837d0ad603ac08680f90a0e10d41dd8281073e134a2bcc0010016002400a80070026004420d841f0832105c1d383b107ca0eb41f7840508120034022826704e209cc02183a3074a0c94116825d04c2058c0b2828d02ce15bc0af847b092611142168479050e0a0c13e82ff04120bcc0fd81f503e20b840f082d7039e071c0df81b705860aec0d282b3032e063c0c3817f02ee0a740b8829104c6104c1e3856b01d6048c09b810d025204f407c80fb022a04cc2828537075614ac207850a8aef002400a80070026106c2bb857908ee10b42b9857b04fa07e40ef82dd0ae207b22bcc0010016002400a800f000e004c0028011083a107c1d383ad07de101420480310082010c2b7815d02be09fc2bc857b03be07940f682e503f215f42bf80e7017e144c209856b07c603ac0a2810d02a603e407d81510a0e141421a83bb085e0f041d581570a12142c12284510896092c0b08575094a12542b182890506096c18182f1041e081c17b8209041a0a14179830105d60894113828106a20d8c279835d09f115fe0058009002a001c00980050022107c1d683ef080a10240188041008615bc0ae815f01a6035407285070a0a10d41dd83df085e0f041d581570a12142c12284510896092c0b08575090a129424a856305120a0c12d830305e2083c10382f70412083414282f306020bac112822705020d441b184f306ba13e22bec0010016003c1d3856f02be03440a780e702a6035c0a1856b0a2515ee000800b0006003c00380130832105c1d383b107ca0114133827104e60e8c1d2825d04c2058c0b2828d02ce05ac0eb82d5039e09ec0e383af037e09940db829505860a7415d8177034a05fc1598187032e063a2bcc0010016002400a8003001e001c009841f0832105c1d383b107ca0114133827104e6010c1d183a504ba09840b18165051a059c248849f0902100414382890506098c181829105fa05c4103829d05e205dc0fc817f05ca061c0f6818f03ca065c0ef82b303ae06940e782bb038e0b0c0df81b68aef00040058009002a001c009841d083e106420b83a707620f94022826704e209cc02183a3074a0974130816302ca0a340b3856f02ba057c1ea83e108920f1c131829102e20a740bb817f030e063c0cb82b3034a0aec16181b7037e071c0e781d703be07940f6857103f215cc13f85770922127c240828705120a0c18182f105fa081a2bbc0010016002400a800f000e004c0028011083e0e9c1d683ef080a10240188041008615bc28980bf0286039c0a980d301aa03940a785070a0a10d41dd842f07820eac0ab8511048a114c12581610aea121425284950ac60a24141825b06060bc4107820705ee0824106828505e60c041758225044e0a041a8836309e60d7427c4575801200540038013000a107c021822d050e0bfc104857509460a0c17882f3040e0bdc17582fd050a0a04109835107260d8c112822709e60d7427c4575802a001c009841b00860a242b0830308860bf413e820705be08040f781fb05cd15ce0048015000e004c20f804309261284222828705120a0c18182f105fa081a2b8c0070026106c20e81f305ca07bc13f82df085a09f22b7c15b02b115a60048015000e004c20e84750ad209fc0fc82e48adb002400a80070026107c021822d0422082c10182f504120a0c17f8495050d15ae00883ef080a0f8c20985148ad3002400a80070026107c021848f093a11fc143828905060c0c17882fd040d) (q (ReplayFast.packedGroup 6 0x100c2368289050609fc131826f06060a44107817104120a74179817703f605fc173818703de063c0f3819703c20acc0ec81a503a20aec16181b7037e071c16681cf03ae077c0f282df03da09f42b8843103f20bc4103820d060208a42bc850701f204ac086813d01e204e429a85370a960dd4212825b04ee0de41b985008af300040058009002a000c007800700260014008841d083e106420b83a707620f94022826704e209cc02183a3074a0974130816302ca0a340b3856d08c615dc24f848108ee10042018289050609fc131826f06060a44107817104120a74179817703f605fc173818703de063c0f3819703c20acc0ec81a503a20aec0e482c3038206dc0dc81bf058a071c15e81cf034e075c15a81df033207940c881ed03120aa42b8818103f20bac15282f1040e08341808225077a10d41dd83c104d20a04135834d072a0ddc1a984f28aef00040058009002a001c00980110836107c20c8417074e0ec41f283ad07de1014204800d008a099c138827300860e8c1d2832504ba09840b18165051a059c0b5816f053605d40be8185031a06542b7815f0ada118c22f827b0aee09bc15881a305720b040da81bd038a073416a81df03ca07b42b8857908f61284222842d08f20a24141827d0606083c10482f303f607d40f882e103c20b5c0e781c7037e06dc16182bb034a0acc0cb818f030e05fc0bb829d02e20a441318413078e15ac0758123026e0434094813d01f203ec08a81330a0a14dc1d5852b081e142a2bcc0010016002400a800700260014008841d083e0f941d683ef080a1024018800d008a0c942b7815d02be0c742b6848d04fe15e420983c70ad6035c0758123026e039c0868129027a032407c80fb022a04cc2838505086a0eec21783c107ea0eac0ab85090a160914228824b081e05841ba85690a6e14ac22182830af60bcc0fd82eb05ce0a040f7839503ce078416b81cf038e0b2c163827704ea0de41b9834b06aa1404278807d011e022a2bdc007008608b4108856f02ba15b410482f9041e0a14109839706f6089c27b835b09f515a6000800b074e0f9401582430a6515e6000800b00120054007800700260014008841b083e106420b83a707620f941d683ef080a1024022826704e209cc02183a3074a0974130816302ca0a340b3856d08c6117c13185130ace0a4405f817101ce0a7406981770a0e05fc21a83bb030e063c0cb82b3034a0aec16181b7037e071c0e782d703c2079c0f782e703f615e414184a308860a2413e830305c2083c0f8820905d2080c0fe4579800600140138043047e08b4108820b0ade057418e856d05ea0bcc17682090502083c1ca8213043e134c18984ce8aef00040058009002a000c007800700260014008841b083a107c20c8417074e0ec41f2804504ce09c4139804307460e9412e826102c6059414681670ade057c2b6846308d2127423f847507ba1194144828304fe098c1818291041e05c4104829d05e605dc0fd817f05ce061c0f7818f03ce065c0f0819d05ae068c0e782b9038e0b040df81b5036e06f416181c5057607340d282d5033e077c0cc81e505be06440f6827d03120aa42b88431084206040fc82eb054a0bc4103820d060208942bb83bd086a0eec1e08269050209ac1ca8377069a0d4c279457780220eb41f784050812141c28f80f9021a03b22b6c0010016002400a8003001e001c009841d083e106420b83a707620f94022826704e209cc02183a3074a08b412e826102c6059414681670ada07f42bb8469091e11fc23a840307ba1194143828304fe098c17f8291041205c4179829d03f605dc173817f03de061c0f3818f03c2065c0ce81a305720b040da81bd038a07342bc856903da07940ef81d705aa073c13d81c7075e06fc13281b7052e0b0c14f82bb02f206940c0819f031206640c845798002002c0048015000e004c008841b0832105c1d883e5075a0fbc202840904ce09c4139856f02be118413d82d505ae077c0e781e505be071c0f6827d037e15c42188421036e07e417582c305e20aec10381a505fa067c1098199043e06440c4818102f20a7c14b826506fa15e4283851f01f2043407645778002002c00480150006003c00380130022106c20e841f0832105c1d383b107ca0eb41f78405081200c401a8041008a099c13882730086093c1d183a5045a0974130816302ca0a340b3816b02de0a6c0ba817d030a06340ca856f02ba09bc15881a305720b040da81bd038a07340ea81dd0aee126c230857b08e211cc248848108ee10042368287050609fc13182ff052208240b882f3053a07ec0bb82e702fe07bc0c381e7031e07840cb81d9056607440d281c90576070416181b9036e0b140df82bd038e0b340d381cf056a075c0cc81df0322079416f818903da09f40c08571086205e40fc82eb053e0bc414b820705ee099417e837d0426087c11385790a0e03e4095810d027a03c409c85370a96151c212825b08a6092c13b828506ca0e4427d4579800a0044013823f0ade057418e843507760a041cf84d28af700040058009002a000c0038013000a004420e841f0832109c1d883e5075a0fbc2028409004e00c401a8041008a09c4139824f047e0e8c1d2856f02ba057c18e857b04f6077c0f281ed0ae207e42bc827f05d207c40f481e305b207440e481c10372) (ReplayFast.packedGroup 2 0x800b00120054001800f000e004c00280110836107420f8419082e0e9c1d883e5075a0fbc2028409006a0104022826704e209cc021824f07460e9412e826102c6059414681670ade057418e856d08c612342bb847108e6127c24084770802)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_8 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_8).2 = 0x200002100000000004206008000000080000001020500000011010200 := by rfl
theorem last_8 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200002100000000004206008000000080000001020500000011010200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_8 ok_8
set_option maxRecDepth 65536 in
private def pr_9 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x9c022823f07460e94182857902ba0c7418783bf0782055c1228161069213b4035808b014a01bc04780ab0092012c03880a709721304269831f097d15f6000800b00120054001800f000e004c008841d083e106420b83a707620f94022826704e2010c1d183a506520974130816302ca0a340b3857d093a11fc23a840307ba15c4144828304fe09ec13183bd086a0c0c14882690502083c0b88209053a0bcc15282eb03020b940c481ed032207940cc81df033e0b540d281cd057607140d681bd036915f6000800b00120054001800f000e004c0028011083a107c20c8417084e0e9c1d883e5075a0fbc2028409006200d4020804504ce09c4021824f07460e94183832506520974130816302ca0a340b3857902ba057c18e826f0afa11c4239849f090211dc200846d05120a0c13f826306060a44107817104120a7417981fb0aee07840ec81d10ad6141c06980f9023e04ac073810d025204f406780f1022204e42a885690a8e10c4210825b0496103c29a853706ea10ac2bf8269054a06040c4819103320ad40d382bd035e06dc0df82cd04ee0de41b984e10a020254050809e8aff0eb402283290af2057c1ec851c8ad7000400580070026004420c83e5008a09c419483bd086a09a414082a505d60604172818903da06440f2819903be0ad40eb81a7039e0af40e381af037e06da2bec0010016001c00980110832105c1d383b107ca0eb41f7840508120064018804504ce09c41d183a506520974130816302ca0a340b3816b02de0a6c2bc815f04f615d42838505077a10d41e083f504620eac134828102ae0a8c176824502fe15dc0b0818703c2063c16b8197039e0acc0e381a5037e0aec0db81ad035e06d415e81bd034e071415a8199032206240c082a5053a05c414a829104ca098c1e3856f01d6043407d850b04961044207857c8ae7002400a80070026107c021822d0422082c10182f504120a0c10784a306060a222bbc1f503e215da2bec001000e011418383250af205740e782cf038e0b2c13c82c704ee0cec13a837906e60cac19884e100d201dc037808f00a6021c26c834509a915ee000800b0012000c007800700260014008841d083e106420b83a707620f941d683ef080a102400c8031008a099c13883a3074a0c94194825d04c2058c0b2828d02ce05ac0b7829b0af2057c2b6857b04de15d42838505077a10d41dd83bf07820fd411883ab04d2055c151824502fe05840c3818f032e0acc0d282bb035a06d40de81c50afa0a0417681f503e215dc0f08573053a05c414a829104ca098c1d783c70ade13fc13d80eb00ae01ec16b810d00de023c0e782cf01f6019404481c70a160b1c125841104ea09e419c832b066213541a284d88ae700040058003001e001c009841907ca09c4152857303020ebc0c4827b03220b5c0cc81cf056a071c0d381bf057a06dc0d74577800e004c20d841d03ce0b840f7827d05ce10b413f45738012000c2bc815f04ca15cc1b7836d06d615da2bec00100160024001800f000e004c002841d083e105c02283a3060a0c942bc815d063a0c3c1a7834906a215f427f836f075e0dac2b584d700ce01d4037808f0096022c25f835309d515f6000800b000e004c002841d082e01141d183050af2057418e830f00ae02a403780ab00c201ac05184c109d60d4c25f457b8002002c00480150006003c00380130022107420f8419082e0e9c1d883e5008a099c138804307460e94194825d04c2058c0b2828d02ce123c24e847f08ea0f741438289050609fc131830305220bf40b88207053a0bc40fc82e503da07940ef81d7039e071c0df81b7035e0af40d381a10336064c0c581830ae20ef413482a5054e060414f8189052e06441328199075e067c13d81a505aa0aec0e681ad038a06f40da457180220eb41f78405081215e40af850701a603e4073810d019e03b42b8457982b605622bbc0010016001c00980050022106c20e8419082e0e9c1d883e5075a0fbc2028409008a099c13883a3074a0ca412e826102c60594146816704de15d42838505077a10d421783f5075609a414082a505da06040fa818903e206440cc82b5034e0af40d781b7037e071c0e781d703be07940f6857704c60a4414b829f054e060c0c5819303360adc0d482bf036206e40e081c903a207640f081e705c207bc13e82e7085a09fa2bbc00100160054003801300220f941d683ef080a1024018800d008a0c9420983c70ade035c0758123026e039c0868129027a032407d81150266142c125840f0aee10b423c852b0a6d15de000800b000e004c008841d083e0e9c1f283ef081200340228307064a09fc29982e705ca14dc0f782eb0a56079c22181e10506076417981d104120b3410782770426088426e45758002002c00783a701a603e4073810d017e03ac2b785128ae7000400580090006001c009841d083e01141d183a5097213fc05680bd017515c6000800b0012005400780070026004421383b107ca0fbc234847f08ea11942a884310842147a2b7c01107de10141f18413078e14522b6c009002a001c009841f008608b4108820b04060bd4104828305fe1254143456b8002002c0048003000a01141d183a5060a0c941a483510982018405a806f017a012405784b906de0dac26b4569802a003c2028409006a093c23884730a95) (q (ReplayFast.packedGroup 5 0xef421a826905020bb42bb81e10ad6123c23f847508060f74143828304fe09ec13182ff052208240b882f3053a0bac15282e5030207b40c481e50322077c0cc82d5033e07340d281c5057606f40da81ac8ad700040058009002a001c00980050022106420b83a707620f941d683ef080a102400c8031008a099c13883a3074a0c94194825d04c2058c0b2828d02ce05ac0b7829b0af2057c2b984610ae20ef41dd83c104d2055c151824502fe05840c3818f032e09bc15981a5057606b40da856b04f615d416b8505039e0fd411883ab038e06fc16381b704ea06bc19c832b07120af40d382b5033206440c482a9030209ac152837f053a05c414a829104ca098c1c183c70ade136407580530162043403780bd01f6019405b850b0986092c19f84d48ad700040058009002a000c00780070026107420f8417074e0ec4022826700860e8c1d2822d04ba09840b18165051a059c2b984630ae21244240847708020a1c141827f04c60bfc148820902e20bcc2b5829c8ae300040058009002a000c00780070026004420e841f0832105c21383a707620f941d683ef080a10240138035007200ec020804504ce09c4021824f047e0e8c1d28329045a0974130816302ca0a340b3857902be15cc24d84630a0e15c406980f9023e04ac09f826f0aea039c0868129027a054c23884730922120423b840108da033c0788111027204ec0a58287050609fc13185510ad2151c17f82910862108412d8453082208240b885370aca0bcc14e842b04aa07ec2ac857f0aee094c13481e1054a07640c081d1031207240c881c1033206e415a81b1034e0afc15e81a9035e0adc0db819b037e064c0e3818b039e0b440c181d704f20a9c0ef838f053e079414b81ed04ca0b941be838503f2140c178822b040e084c17e45738002002c00480150006003c00380130022106c20e841f0832105c1d383b107ca0eb41f7840508120114133827100860e8c1d2832904ba09840b18165051a059c2bc815f0ae615f42bd84710922127c24084770802100c236828705120a0c13f826304de0c0c14882fd02e2081c14e82f102ee07e40bf82e5030e07b40c781e5032e077c15981d7034a073c15d81c7035a06fc0da81b7037a06bc0e282bd039a069c0ea82b503ba066416e819104fa0624218842103020a9413483bd07b2141c07c811f021a04a407881110a6e10ac28e457d80120054007800500220eb41f784050812009c01a803b049e08fc2bc815f091a117c2be839504aa0d3c1a383770b02141c2b8812b0aea04f42388473093e04e409d85690a8e114c2b245818002002c001800700260014008841d082e) (ReplayFast.packedGroup 2 0x48015000a00442bc857308c215c421a83bb0782055c12281610ada0d3c1a8839f0b0115b6000800b00120054001800f000e004c008841d083e106420b83a707620f94022826704e2010c1d183a5065208b412e826102c6059414681670ae6118c230856d0ae2)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_9 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_9).2 = 0x200002100000000004206008000000080000002020500000011010200 := by rfl
theorem last_9 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200002100000000004206008000000080000002020500000011010200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_9 ok_9
set_option maxRecDepth 65536 in
private def pr_10 : ReplayFast.Prog := (q (ReplayFast.packedGroup 3 0x34c08f80e7025202fc06781170ada14b4211856a8adf00040058015001e00441d383ad07de1014205840d006a093c2b8815d02be15bc1f483ab0a0a034c07c811f0256039c0868129027a02fc06780eb022e04e42968547084611cc2b5851307c60f1c28a457182b605622b7c00100160054007800500220e9c1d683ef080a102c2068035049e15a406a80fb021e04d4073810d025204f405f80cf01d6047c09281310a0e14142a383df07ce11cc29684230ad6144c1e385148adb00040058015001e0e9c20984710a2515ae000800b001200540038013084e0ec41f2847f08ea15422b4c3ad080a103428883d50a15) (q (ReplayFast.packedGroup 1 0x57c2b785730ad20354087813501ce04a409e80bf019e047c098856d0a0a15ac1f384230a5915ce0058011075a0fbc202840b081a15bc1f483ab0a0a) (ReplayFast.packedGroup 0 0x1600441d683ef080a102c206857102ba)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_10 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_10).2 = 0x200002200000000004206008000000080000001000000000011010000 := by rfl
theorem last_10 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200002200000000004206008000000080000001000000000011010000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_10 ok_10
set_option maxRecDepth 65536 in
private def pr_11 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x290481)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_11 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_11).2 = 0x200000000000000000000000000000002000000000000000000 := by rfl
theorem last_11 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200000000000000000000000000000002000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_11 ok_11
set_option maxRecDepth 65536 in
private def pr_12 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x1b0465)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_12 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_12).2 = 0x2000000000000000000000000000000020000 := by rfl
theorem last_12 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_12 ok_12
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
private theorem unit_pin {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have b112 : plus l z d 112 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 112 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j6.mpr trivial)
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j8.mpr trivial)
  have b73 : plus l z d 73 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 73 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 8 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  have b28 : plus l z d 28 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 28 = true ↔ (∃ i,(z i).2.val=27 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 27 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b32 : plus l z d 32 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j11.mpr trivial)
  have b79 : plus l z d 79 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 79 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b14 : plus l z d 14 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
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
      exact peel_all [17,145] _ (Reuse27.last_12 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b8,b72]) rfl
    ·
      have b8 : plus l z d 8 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 7 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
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
          exact peel_all [73,201] _ (Reuse27.last_11 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b36,b100]) rfl
        ·
          have b36 : plus l z d 36 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 36 = true ↔ (∃ i,(z i).2.val=35 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 35 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_36) (eq.mp a))
          exact peel_all [16,24,28,72,103,135,145,146,153,158,201,205,225] _ (Reuse27.last_10 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b8,b12,b14,b36,b51,b67,b72,b73,b76,b79,b100,b102,b112]) rfl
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
          exact peel_all [9,16,24,28,56,58,65,73,103,135,145,146,153,158,200,205,225] _ (Reuse27.last_9 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b8,b12,b14,b28,b29,b32,b36,b51,b67,b72,b73,b76,b79,b100,b102,b112]) rfl
        ·
          have b36 : plus l z d 36 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 36 = true ↔ (∃ i,(z i).2.val=35 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 35 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_36) (eq.mp a))
          exact peel_all [9,16,24,28,56,58,65,72,103,135,145,146,153,158,200,205,225] _ (Reuse27.last_8 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b8,b12,b14,b28,b29,b32,b36,b51,b67,b72,b73,b76,b79,b100,b102,b112]) rfl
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
          exact peel_all [9,17,24,28,56,58,65,72,103,135,146,153,158,201,205,225] _ (Reuse27.last_6 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b8,b12,b14,b28,b29,b32,b36,b51,b67,b73,b76,b79,b100,b102,b112]) rfl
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
          exact peel_all [9,17,73,135] _ (Reuse27.last_5 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl <;> simp [b4,b8,b36,b67]) rfl
        ·
          have b36 : plus l z d 36 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 36 = true ↔ (∃ i,(z i).2.val=35 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 35 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_36) (eq.mp a))
          exact peel_all [9,17,24,28,56,58,65,72,103,135,146,153,158,200,205,225] _ (Reuse27.last_4 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b8,b12,b14,b28,b29,b32,b36,b51,b67,b73,b76,b79,b100,b102,b112]) rfl
    ·
      have b8 : plus l z d 8 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 7 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
      by_cases h_75 : (∃ i,(z i).2.val=10 ∧ (z i).1≠(z 0).1)
      ·
        have b75 : plus l z d 75 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 75 = true ↔ (∃ i,(z i).2.val=10 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 10 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_75)
        by_cases h_11 : (∃ i,(z i).2.val=10 ∧ (z i).1=(z 0).1)
        ·
          have b11 : plus l z d 11 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 11 = true ↔ (∃ i,(z i).2.val=10 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 10 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_11)
          exact peel_all [23,151] _ (Reuse27.last_3 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b11,b75]) rfl
        ·
          have b11 : plus l z d 11 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 11 = true ↔ (∃ i,(z i).2.val=10 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 10 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_11) (eq.mp a))
          exact peel_all [6,9,16,22,24,28,56,58,65,103,135,144,146,151,153,158,205,225] _ (Reuse27.last_2 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b8,b11,b12,b14,b28,b29,b32,b51,b67,b72,b73,b75,b76,b79,b102,b112]) rfl
      ·
        have b75 : plus l z d 75 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 75 = true ↔ (∃ i,(z i).2.val=10 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 10 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_75) (eq.mp a))
        by_cases h_11 : (∃ i,(z i).2.val=10 ∧ (z i).1=(z 0).1)
        ·
          have b11 : plus l z d 11 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 11 = true ↔ (∃ i,(z i).2.val=10 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 10 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_11)
          exact peel_all [6,9,16,23,24,28,56,58,65,103,135,144,146,150,153,158,205,225] _ (Reuse27.last_1 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b8,b11,b12,b14,b28,b29,b32,b51,b67,b72,b73,b75,b76,b79,b102,b112]) rfl
        ·
          have b11 : plus l z d 11 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 11 = true ↔ (∃ i,(z i).2.val=10 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 10 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_11) (eq.mp a))
          exact peel_all [6,9,16,22,24,28,56,58,65,103,135,144,146,150,153,158,205,225] _ (Reuse27.last_0 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b8,b11,b12,b14,b28,b29,b32,b51,b67,b72,b73,b75,b76,b79,b102,b112]) rfl
