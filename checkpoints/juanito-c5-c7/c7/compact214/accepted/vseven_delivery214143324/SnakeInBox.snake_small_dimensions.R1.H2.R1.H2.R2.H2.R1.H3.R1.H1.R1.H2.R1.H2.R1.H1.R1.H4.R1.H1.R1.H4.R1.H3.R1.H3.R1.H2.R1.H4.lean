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
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 112706183635021)) (leaf 58383297)) (.fork (.fork (leaf 4424089) (leaf 901291679798411096616602468428)) (leaf 35736342732817))) (.fork (.fork (.fork (leaf 4235779) (leaf 139100905971885)) (leaf 54628696190)) (.fork (.fork (leaf 54319569) (leaf 1247918824308831417896466317432)) (leaf 69826438291503)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 127008827564131)) (leaf 43219853397)) (.fork (.fork (leaf 4506001) (leaf 1064700371365736244199323451438)) (leaf 61029808365607))) (.fork (.fork (.fork (leaf 4276601) (leaf 747768374289135386171611070478)) (leaf 463241732871)) (.fork (leaf 56367819) (leaf 95119231787051))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (bothC h 41 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 123709622395033)) (leaf 38118957065)) (.fork (.fork (leaf 4456873) (leaf 965653078595662189055595044870)) (leaf 51129505521691))) (.fork (.fork (.fork (leaf 4260119) (leaf 141303956250849)) (leaf 452771472107)) (.fork (leaf 55450203) (leaf 70927023824991)))) (.fork (.fork (.fork (.fork (leaf 4211039) (leaf 134702322065461)) (leaf 48856629288)) (.fork (.fork (leaf 4972718) (leaf 1158785629363652716748094996564)) (leaf 65427989127267))) (.fork (.fork (.fork (leaf 4334095) (leaf 827006209981051255601953816590)) (leaf 473846227747)) (.fork (leaf 57285435) (leaf 99517413531813))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bothC h 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩,⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,(carry (missingC h 19 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 118210990497927)) (leaf 58384717)) (.fork (.fork (leaf 4440517) (leaf 931005867408065628105368862776)) (leaf 40134925950981))) (.fork (.fork (.fork (leaf 4243797) (leaf 140200551768223)) (leaf 447939044063)) (.fork (leaf 54860307) (leaf 70926889525313)))) (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 132503030833321)) (leaf 45099130993)) (.fork (.fork (leaf 4522497) (leaf 1134023806189564056888371396682)) (leaf 62129454243913))) (.fork (.fork (.fork (leaf 4309265) (leaf 792339658304644127970357018656)) (leaf 470490374939)) (.fork (leaf 56924943) (leaf 96214716899371))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel))⟩,(incC true 11 22 4 (by decide +kernel))⟩,⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel))⟩,(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(incC true 26 52 7 (by decide +kernel))⟩,⟨(monoC true 23 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 124801482776611)) (leaf 42280214599)) (.fork (.fork (leaf 4473315) (leaf 1010224360840251973481320742936)) (leaf 56630687899719))) (.fork (.fork (.fork (leaf 4260217) (leaf 673482905652448238364382052364)) (leaf 460020114175)) (.fork (leaf 56007327) (leaf 87420906365063)))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 137997233135739)) (leaf 51944013910)) (.fork (.fork (leaf 53188935) (leaf 1198399711211152762293703704676)) (leaf 68725718556701))) (.fork (.fork (.fork (leaf 4407755) (leaf 846815668756404478836625424406)) (leaf 478410187567)) (.fork (leaf 57826173) (leaf 102815008776219))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(incC true 19 38 6 (by decide +kernel))⟩,⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(incC true 31 62 11 (by decide +kernel))⟩,⟨(monoC true 28 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 112711552868493)) (leaf 58384687)) (.fork (.fork (leaf 4424177) (leaf 911196409186092210184163819568)) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4243763) (leaf 139104933028021)) (leaf 443375084243)) (.fork (.fork (leaf 54663675) (leaf 1267728283084220674327277207680)) (leaf 70926084186193)))) (.fork (.fork (.fork (.fork (leaf 7129) (leaf 130307497500845)) (leaf 43891023967)) (.fork (.fork (leaf 4506089) (leaf 1119166712108022117865006071876)) (leaf 62127843434513))) (.fork (.fork (.fork (leaf 4292977) (leaf 762606125262424593148619816980)) (leaf 464852542219)) (.fork (leaf 56548065) (leaf 96210421899303))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩,(endC h 22 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(incC true 8 16 3 (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩,(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(incC true 22 44 9 (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 123709890928845)) (leaf 40669405231)) (.fork (.fork (leaf 4473241) (leaf 990414902064898750246649135120)) (leaf 56628003282983))) (.fork (.fork (.fork (leaf 4260175) (leaf 141304358969569)) (leaf 455858856691)) (.fork (leaf 55827081) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 136901614280857)) (leaf 50601672770)) (.fork (.fork (leaf 5021876) (leaf 1188499817268455151218130681952)) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 4407727) (leaf 841863304062539150880236142612)) (leaf 475457037097)) (.fork (leaf 57629541) (leaf 100617059360903))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel))⟩,(incC true 16 32 8 (by decide +kernel))⟩,⟨(monoC true 17 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 25 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 29 59 11 (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 577) (leaf 123705863954585)) (leaf 58384743)) (.fork (.fork (leaf 4440573) (leaf 935920755438411884356153589818)) (leaf 44535523156041))) (.fork (.fork (.fork (leaf 4243835) (leaf 140204578824383)) (leaf 451160662759)) (.fork (leaf 55056939) (leaf 70926889607285)))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 132506789388457)) (leaf 46843117578)) (.fork (.fork (leaf 4555249) (leaf 1138976170883411369896697167948)) (leaf 62129856913511))) (.fork (.fork (.fork (leaf 4309361) (leaf 817101480593356630685620125706)) (leaf 472101184289)) (.fork (leaf 57105189) (leaf 97318390276241))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(endC h 50 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel))⟩,(incC true 13 26 6 (by decide +kernel))⟩,⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [51, 52, 55, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(incC true 27 55 8 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 655) (leaf 124802288115811)) (leaf 42686259806)) (.fork (.fork (leaf 4489697) (leaf 1049843277800734667185862017064)) (leaf 57731273482279))) (.fork (.fork (.fork (leaf 4276531) (leaf 732911281978543932467369525284)) (leaf 461630923525)) (.fork (leaf 56187573) (leaf 91818818592899)))) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 138005018599603)) (leaf 53689057392)) (.fork (.fork (leaf 53762445) (leaf 1228113899115946189564484649072)) (leaf 68727597867061))) (.fork (.fork (.fork (leaf 4407791) (leaf 866625126424957557949212508190)) (leaf 24740957921293)) (.fork (leaf 58039191) (leaf 105015642808479))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel))⟩,(incC true 20 41 7 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 15, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 112707257376845)) (leaf 58384681)) (.fork (.fork (leaf 4424161) (leaf 911196409186092209084383756336)) (leaf 35737416605737))) (.fork (.fork (.fork (leaf 4243755) (leaf 139104127393965)) (leaf 437334549187)) (.fork (.fork (leaf 54499815) (leaf 1252872095844639916863203786938)) (leaf 69826975162455)))) (.fork (.fork (.fork (.fork (leaf 681) (leaf 129207986053219)) (leaf 43488321625)) (.fork (.fork (leaf 4506057) (leaf 1084509830362490931463398277174)) (leaf 62127843418129))) (.fork (.fork (.fork (leaf 4292929) (leaf 747768376060085868192602603534)) (leaf 464584073995)) (.fork (leaf 56515293) (leaf 96210421866511))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,(endC h 19 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,(incC true 4 8 2 (by decide +kernel))⟩,⟨⟨(monoC true 10 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩,(incC true 22 44 7 (by decide +kernel))⟩,⟨(monoC true 21 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 123709622509721)) (leaf 40132468775)) (.fork (.fork (leaf 4456945) (leaf 990414901474535384244131266576)) (leaf 52232641470487))) (.fork (.fork (.fork (leaf 4260143) (leaf 141304224751841)) (leaf 455590388467)) (.fork (leaf 55794309) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 134702591025205)) (leaf 49796268086)) (.fork (.fork (leaf 5014111) (leaf 1188490447982663666200514658400)) (leaf 66527500754985))) (.fork (.fork (.fork (leaf 4407711) (leaf 831958574674898568059919335440)) (leaf 475188568873)) (.fork (leaf 57449295) (leaf 99517816021045))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel))⟩,(carry (bothC h 18 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel))⟩,(incC true 29 59 9 (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 122606218076303)) (leaf 58384725)) (.fork (.fork (leaf 4440533) (leaf 931005867666333557036501631032)) (leaf 44531361898505))) (.fork (.fork (.fork (leaf 4243821) (leaf 140204577906811)) (leaf 450892194535)) (.fork (leaf 55024167) (leaf 70926889607261)))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 132506252353741)) (leaf 45636067449)) (.fork (.fork (leaf 4538769) (leaf 1138976170883411369896294056012)) (leaf 62129856897071))) (.fork (.fork (.fork (leaf 4309293) (leaf 812149115899509319876720771140)) (leaf 470758843163)) (.fork (leaf 57072417) (leaf 96218610196615))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel))⟩,(endC h 41 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 13 26 4 (by decide +kernel))⟩,⟨(monoC true 13 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bothC h 59 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 124801482793059)) (leaf 42548682827)) (.fork (.fork (leaf 4489617) (leaf 1049828770395719859609753681960)) (leaf 56631493189671))) (.fork (.fork (.fork (leaf 4276489) (leaf 688339999733882083300511727622)) (leaf 460288582399)) (.fork (leaf 56154801) (leaf 88521357598865)))) (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 138004481728715)) (leaf 52883652708)) (.fork (.fork (leaf 53582199) (leaf 1208304440598833875863278780520)) (leaf 68727060930605))) (.fork (.fork (.fork (leaf 4407763) (leaf 851768033450251791294456725528)) (leaf 11545476112387)) (.fork (leaf 58006419) (leaf 105015105871919))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 36 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩,⟨(monoC true 19 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 114912724033613)) (leaf 58384695)) (.fork (.fork (leaf 4432411) (leaf 921101138278652443468940214356)) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 4243789) (leaf 139105067163771)) (leaf 444985893593)) (.fork (leaf 54696447) (leaf 70926621122665)))) (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 131404458745903)) (leaf 44562194537)) (.fork (.fork (leaf 4522465) (leaf 1129071441495734758279226654792)) (leaf 62127843434573))) (.fork (.fork (.fork (leaf 4292989) (leaf 767577834835439091427274276902)) (leaf 467671458581)) (.fork (leaf 56892171) (leaf 96211495673895))))) :=
  ⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 9 19 4 (by decide +kernel))⟩,⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bothC h 51 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 24 49 8 (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 123710025162911)) (leaf 41743278143)) (.fork (.fork (leaf 4473271) (leaf 1010214688548219814063071363096)) (leaf 56628540203047))) (.fork (.fork (.fork (leaf 4260199) (leaf 668530539777937239348428750854)) (leaf 457201197817)) (.fork (leaf 55974555) (leaf 85218258296859)))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 136905372803273)) (leaf 51407077454)) (.fork (.fork (leaf 5218911) (leaf 1188499817268455153417690808416)) (leaf 66528440279127))) (.fork (.fork (.fork (leaf 4407743) (leaf 841863304062557166928214392852)) (leaf 476933612333)) (.fork (leaf 57662313) (leaf 101716973658265))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)) (by decide +kernel))⟩,(incC true 17 35 7 (by decide +kernel))⟩,⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,(carry (missingC h 38 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 30 61 11 (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 601) (leaf 123709085556937)) (leaf 58384765)) (.fork (.fork (leaf 4456857) (leaf 945862961526514563876414799934)) (leaf 48934106603593))) (.fork (.fork (.fork (leaf 4260105) (leaf 140204713140347)) (leaf 452503003883)) (.fork (leaf 55417431) (leaf 70927023743041)))) (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 133606032564323)) (leaf 47380054034)) (.fork (.fork (leaf 4563499) (leaf 1143928535577249675705230409806)) (leaf 65427854778423))) (.fork (.fork (.fork (leaf 4325697) (leaf 827006209980988204657079271438)) (leaf 472369652513)) (.fork (leaf 57252663) (leaf 97318524526761))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(endC h 61 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,(incC true 14 28 5 (by decide +kernel))⟩,⟨(monoC true 15 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 125907840344261)) (leaf 42951385169)) (.fork (.fork (leaf 4489723) (leaf 1059748007188411278803332268172)) (leaf 61027123585067))) (.fork (.fork (.fork (leaf 4276553) (leaf 742796666782183246296282071052)) (leaf 462973264647)) (.fork (leaf 56335047) (leaf 95111849812011)))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 138005152948451)) (leaf 54225993848)) (.fork (.fork (leaf 53942691) (leaf 1228113899115955198964373520496)) (leaf 68727732084829))) (.fork (.fork (.fork (leaf 4407803) (leaf 866625127531766708720460546078)) (leaf 34637770743823)) (.fork (leaf 58203051) (leaf 109412615250051))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,(incC true 21 42 6 (by decide +kernel))⟩,⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 59 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 112707257344075)) (leaf 58384669)) (.fork (.fork (leaf 4424105) (leaf 911196408632676376074215096368)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 4243741) (leaf 139103322218701)) (leaf 435857973953)) (.fork (.fork (leaf 54483429) (leaf 1247920940039696207939779362936)) (leaf 69826572574823)))) (.fork (.fork (.fork (.fork (leaf 679) (leaf 128108474425541)) (leaf 43354087511)) (.fork (.fork (leaf 4506025) (leaf 1084492905179650891422031331382)) (leaf 62126769446957))) (.fork (.fork (.fork (leaf 4292893) (leaf 747768376060085868192602570766)) (leaf 464449839883)) (.fork (leaf 56498907) (leaf 95119232573485))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 54, 102] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨⟨(monoC true 10 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩,(incC true 22 44 6 (by decide +kernel))⟩,⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 625) (leaf 123709622493337)) (leaf 38655893521)) (.fork (.fork (leaf 4456929) (leaf 990405230067978467210733617168)) (leaf 51132995575837))) (.fork (.fork (.fork (leaf 4260137) (leaf 141304224686305)) (leaf 455456154355)) (.fork (leaf 55777923) (leaf 76425118900227)))) (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 134702322327605)) (leaf 49259331630)) (.fork (.fork (leaf 5014110) (leaf 1158785629363652716749034520660)) (leaf 66526426882121))) (.fork (.fork (.fork (leaf 4407687) (leaf 827006209981051255601953849358)) (leaf 473980461859)) (.fork (leaf 57432909) (leaf 99517815234611))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(monoC true 26 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 120407194820635)) (leaf 58384719)) (.fork (.fork (leaf 4440525) (leaf 931005867666333557035696324664)) (leaf 43433863553039))) (.fork (.fork (.fork (leaf 4243805) (leaf 140202833862815)) (leaf 448073278175)) (.fork (leaf 54876693) (leaf 70926889590849)))) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 132503030849709)) (leaf 45501833335)) (.fork (.fork (leaf 4530727) (leaf 1138971334737397541162416439372)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4309291) (leaf 792339658304644129070137147440)) (leaf 470624609051)) (.fork (leaf 57056031) (leaf 96217938911367))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,(endC h 38 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel))⟩,(incC true 26 52 8 (by decide +kernel))⟩,⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 647) (leaf 124801482776643)) (leaf 42414448713)) (.fork (.fork (leaf 4473321) (leaf 1025081454921766890906921844766)) (leaf 56630687948871))) (.fork (.fork (.fork (leaf 4268551) (leaf 688339998553290462583100424198)) (leaf 460154348287)) (.fork (leaf 56138415) (leaf 87421443301511)))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 138004481728683)) (leaf 52212482138)) (.fork (.fork (leaf 53565813) (leaf 1208302022488926717672722595944)) (leaf 68726792233005))) (.fork (.fork (.fork (leaf 4407759) (leaf 846815668756404478836625522758)) (leaf 7147429601283)) (.fork (leaf 57842559) (leaf 103915996749877))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel))⟩,(incC true 19 38 7 (by decide +kernel))⟩,⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,(carry (missingC h 44 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 113810124955783)) (leaf 58384693)) (.fork (.fork (leaf 4424189) (leaf 911196409186092210184164016176)) (leaf 35738356211759))) (.fork (.fork (.fork (leaf 4243765) (leaf 139105066262651)) (leaf 443509318355)) (.fork (.fork (leaf 54680061) (leaf 2832537685053138941085243776625896084418019386)) (leaf 70926621089857)))) (.fork (.fork (.fork (.fork (leaf 1105924) (leaf 130307766132963)) (leaf 44025258081)) (.fork (.fork (leaf 4522393) (leaf 1124119076801887445821395845190)) (leaf 62127843434569))) (.fork (.fork (.fork (leaf 4292987) (leaf 767577834835439091427274178582)) (leaf 467537224469)) (.fork (leaf 56875785) (leaf 96211495673871))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩,(endC h 25 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(monoC true 11 4 (by decide)),(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel))⟩,(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 24 49 7 (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 123710025097375)) (leaf 41206341687)) (.fork (.fork (leaf 4473257) (leaf 990414902064898750246649167888)) (leaf 56628540153895))) (.fork (.fork (.fork (leaf 4260191) (leaf 653673446877058986333161201670)) (leaf 457066963705)) (.fork (leaf 55958169) (leaf 85214231765019)))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 136904298930329)) (leaf 51004375112)) (.fork (.fork (leaf 5218380) (leaf 1188499817268455153417153937504)) (leaf 66528305913909))) (.fork (.fork (.fork (leaf 4407735) (leaf 841863304062557165278745624596)) (leaf 476799378221)) (.fork (leaf 57645927) (leaf 101716973494325))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel))⟩,(carry (bothC h 26 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 35 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 123709085556881)) (leaf 58384761)) (.fork (.fork (leaf 4456849) (leaf 940910596906454227163330347068)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 4243837) (leaf 140204578857083)) (leaf 452368769771)) (.fork (leaf 55401045) (leaf 70927023349823)))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 132507057627309)) (leaf 47245819920)) (.fork (.fork (leaf 4555257) (leaf 1138976170883411369896697168012)) (leaf 65427317923927))) (.fork (.fork (.fork (leaf 4325661) (leaf 822024830477183337389646970892)) (leaf 472235418401)) (.fork (leaf 57236277) (leaf 97318524526737))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel))⟩,(endC h 59 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,(incC true 27 55 9 (by decide +kernel))⟩,⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 657) (leaf 125906229502117)) (leaf 42817151055)) (.fork (.fork (leaf 4489713) (leaf 1054795642494563965795006758954)) (leaf 57731273482311))) (.fork (.fork (.fork (leaf 4276533) (leaf 737863646672391243276268879882)) (leaf 461765157637)) (.fork (leaf 56318661) (leaf 95111044505643)))) (.fork (.fork (.fork (.fork (leaf 4227437) (leaf 138005018599635)) (leaf 53823291506)) (.fork (.fork (leaf 53926305) (leaf 1228113899115955198962762645616)) (leaf 68727732019293))) (.fork (.fork (.fork (leaf 4407799) (leaf 866625127531766708720460480542)) (leaf 29140078338053)) (.fork (leaf 58186665) (leaf 107211444477955))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (bothC h 38 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩,(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39, 63, 15, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 112707257475149)) (leaf 58384685)) (.fork (.fork (leaf 4424165) (leaf 911196409186092210183895384112)) (leaf 35737416622125))) (.fork (.fork (.fork (leaf 4243757) (leaf 139104664461493)) (leaf 437468783299)) (.fork (.fork (leaf 54516201) (leaf 1257824460501553204927940493436)) (leaf 69827109511271)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 130303738617901)) (leaf 43756789853)) (.fork (.fork (leaf 4506061) (leaf 1104319288916514748262704857150)) (leaf 62127843418185))) (.fork (.fork (.fork (leaf 4292945) (leaf 757673105447744466510940487698)) (leaf 464718308107)) (.fork (leaf 56531679) (leaf 96210421899279))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 4 8 3 (by decide +kernel))⟩,⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩,(carry (bothC h 45 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 87, 127, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 633) (leaf 123709890896077)) (leaf 40266702889)) (.fork (.fork (leaf 4465183) (leaf 990414902064898750246514917392)) (leaf 52232775720983))) (.fork (.fork (.fork (leaf 4260161) (leaf 141304358904033)) (leaf 455724622579)) (.fork (leaf 55810695) (leaf 85214097530891)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 134705544077493)) (leaf 50064736314)) (.fork (.fork (leaf 5021748) (leaf 1188499817268446144018875940960)) (leaf 66527500755017))) (.fork (.fork (.fork (leaf 4407723) (leaf 836910939368709852820780105746)) (leaf 475322802985)) (.fork (leaf 57465681) (leaf 100616656707719))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel))⟩,(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 16 32 7 (by decide +kernel))⟩,⟨(monoC true 17 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 25 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 122608365592731)) (leaf 58384727)) (.fork (.fork (leaf 4440547) (leaf 931005867666333557036501762104)) (leaf 44535120453641))) (.fork (.fork (.fork (leaf 4243829) (leaf 140204578791547)) (leaf 451026428647)) (.fork (leaf 55040553) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 132506789159081)) (leaf 46173003905)) (.fork (.fork (leaf 4538777) (leaf 1138976170883411369896696709196)) (leaf 62129856897103))) (.fork (.fork (.fork (leaf 4309323) (leaf 817101480593356629586108497930)) (leaf 470893077275)) (.fork (leaf 57088803) (leaf 97318390046765))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 13 26 5 (by decide +kernel))⟩,⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(incC true 26 52 10 (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 124801751244899)) (leaf 42682916941)) (.fork (.fork (leaf 4489631) (leaf 1049843277800703140339202981928)) (leaf 57730333745161))) (.fork (.fork (.fork (leaf 4276521) (leaf 703197093815532109814848192524)) (leaf 461496689413)) (.fork (leaf 56171187) (leaf 89619258433539)))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 138004750229731)) (leaf 53286355050)) (.fork (.fork (leaf 53746059) (leaf 1223161534422098876556561989742)) (leaf 68727329169461))) (.fork (.fork (.fork (leaf 4407779) (leaf 861672762837928402911926845516)) (leaf 22541129293829)) (.fork (leaf 58022805) (leaf 105015105904687))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 37 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩,(incC true 20 41 6 (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 117110136316053)) (leaf 58384705)) (.fork (.fork (leaf 4440493) (leaf 926053502972490749277473783862)) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 4243795) (leaf 139105067229307)) (leaf 445120127705)) (.fork (leaf 54843921) (leaf 70926621139061)))) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 132503030833297)) (leaf 44964896879)) (.fork (.fork (leaf 4522493) (leaf 1129071441495734758279360872520)) (leaf 62129454243881))) (.fork (.fork (.fork (leaf 4301323) (leaf 792339655980340863884071403552)) (leaf 467805692693)) (.fork (leaf 56908557) (leaf 96211495673899))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,(endC h 31 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 43, 27, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 9 19 5 (by decide +kernel))⟩,⟨(monoC true 12 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩,(carry (bothC h 54 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 643) (leaf 123710025212121)) (leaf 41877512257)) (.fork (.fork (leaf 4473289) (leaf 1010224359954776731096469012504)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 4260209) (leaf 668530540958528860065840054278)) (leaf 457335431929)) (.fork (leaf 55990941) (leaf 86322064891931)))) (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 136905641074869)) (leaf 51809779796)) (.fork (.fork (leaf 53002939) (leaf 1193447346517305449837751713954)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 4407751) (leaf 846815668756404478286534066198)) (leaf 478275953455)) (.fork (leaf 57809787) (leaf 101717107974297))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)) (by decide +kernel))⟩,(incC true 17 35 8 (by decide +kernel))⟩,⟨(monoC true 18 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,(carry (missingC h 41 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 2 4 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(incC true 31 62 10 (by decide +kernel))⟩,⟨(monoC true 28 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 123709085573325)) (leaf 58399683)) (.fork (.fork (leaf 4456863) (leaf 950815326183454880137596502112)) (leaf 48934106603603))) (.fork (.fork (.fork (leaf 4260113) (leaf 141302345490649)) (leaf 452637237995)) (.fork (leaf 55433817) (leaf 70927023808577)))) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 133606435217507)) (leaf 48453926946)) (.fork (.fork (leaf 4972590) (leaf 1153833264669805403740172337234)) (leaf 65427854876711))) (.fork (.fork (.fork (leaf 4325755) (leaf 827006209981051255051862458382)) (leaf 473711993635)) (.fork (leaf 57269049) (leaf 99513654485043))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(monoC true 31 11 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel))⟩,(incC true 14 28 6 (by decide +kernel))⟩,⟨(monoC true 15 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(incC true 28 56 9 (by decide +kernel))⟩,⟨(monoC true 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 125908377247941)) (leaf 43085619283)) (.fork (.fork (leaf 4497955) (leaf 1064685864255900868649226977326)) (leaf 61029808201775))) (.fork (.fork (.fork (leaf 4276569) (leaf 747749031476021552104815771662)) (leaf 463107498759)) (.fork (leaf 56351433) (leaf 95115071037483)))) (.fork (.fork (.fork (.fork (leaf 4227457) (leaf 138005287166179)) (leaf 54494462076)) (.fork (.fork (leaf 54303183) (leaf 1242968575382764907675556429942)) (leaf 69823350956079))) (.fork (.fork (.fork (leaf 4424081) (leaf 886434585716887172541300916262)) (leaf 34637770743847)) (.fork (leaf 58219437) (leaf 112706183602251))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel))⟩,(incC true 21 42 7 (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 112706183635021)) (leaf 58383297)) (.fork (.fork (leaf 4424089) (leaf 901291679798411096616602468428)) (leaf 35736342732817))) (.fork (.fork (.fork (leaf 4235779) (leaf 139100905971885)) (leaf 54628696190)) (.fork (.fork (leaf 54319569) (leaf 1247918824308831417896466317432)) (leaf 69826438291503)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 127008827564131)) (leaf 43219853397)) (.fork (.fork (leaf 4506001) (leaf 1064700371365736244199323451438)) (leaf 61029808365607))) (.fork (.fork (.fork (leaf 4276601) (leaf 747768374289135386171611070478)) (leaf 463241732871)) (.fork (leaf 56367819) (leaf 95119231787051))))) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 123709622395033)) (leaf 38118957065)) (.fork (.fork (leaf 4456873) (leaf 965653078595662189055595044870)) (leaf 51129505521691))) (.fork (.fork (.fork (leaf 4260119) (leaf 141303956250849)) (leaf 452771472107)) (.fork (leaf 55450203) (leaf 70927023824991)))) (.fork (.fork (.fork (.fork (leaf 4211039) (leaf 134702322065461)) (leaf 48856629288)) (.fork (.fork (leaf 4972718) (leaf 1158785629363652716748094996564)) (leaf 65427989127267))) (.fork (.fork (.fork (leaf 4334095) (leaf 827006209981051255601953816590)) (leaf 473846227747)) (.fork (leaf 57285435) (leaf 99517413531813)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 118210990497927)) (leaf 58384717)) (.fork (.fork (leaf 4440517) (leaf 931005867408065628105368862776)) (leaf 40134925950981))) (.fork (.fork (.fork (leaf 4243797) (leaf 140200551768223)) (leaf 447939044063)) (.fork (leaf 54860307) (leaf 70926889525313)))) (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 132503030833321)) (leaf 45099130993)) (.fork (.fork (leaf 4522497) (leaf 1134023806189564056888371396682)) (leaf 62129454243913))) (.fork (.fork (.fork (leaf 4309265) (leaf 792339658304644127970357018656)) (leaf 470490374939)) (.fork (leaf 56924943) (leaf 96214716899371))))) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 124801482776611)) (leaf 42280214599)) (.fork (.fork (leaf 4473315) (leaf 1010224360840251973481320742936)) (leaf 56630687899719))) (.fork (.fork (.fork (leaf 4260217) (leaf 673482905652448238364382052364)) (leaf 460020114175)) (.fork (leaf 56007327) (leaf 87420906365063)))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 137997233135739)) (leaf 51944013910)) (.fork (.fork (leaf 53188935) (leaf 1198399711211152762293703704676)) (leaf 68725718556701))) (.fork (.fork (.fork (leaf 4407755) (leaf 846815668756404478836625424406)) (leaf 478410187567)) (.fork (leaf 57826173) (leaf 102815008776219))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 112711552868493)) (leaf 58384687)) (.fork (.fork (leaf 4424177) (leaf 911196409186092210184163819568)) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4243763) (leaf 139104933028021)) (leaf 443375084243)) (.fork (.fork (leaf 54663675) (leaf 1267728283084220674327277207680)) (leaf 70926084186193)))) (.fork (.fork (.fork (.fork (leaf 7129) (leaf 130307497500845)) (leaf 43891023967)) (.fork (.fork (leaf 4506089) (leaf 1119166712108022117865006071876)) (leaf 62127843434513))) (.fork (.fork (.fork (leaf 4292977) (leaf 762606125262424593148619816980)) (leaf 464852542219)) (.fork (leaf 56548065) (leaf 96210421899303))))) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 123709890928845)) (leaf 40669405231)) (.fork (.fork (leaf 4473241) (leaf 990414902064898750246649135120)) (leaf 56628003282983))) (.fork (.fork (.fork (leaf 4260175) (leaf 141304358969569)) (leaf 455858856691)) (.fork (leaf 55827081) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 136901614280857)) (leaf 50601672770)) (.fork (.fork (leaf 5021876) (leaf 1188499817268455151218130681952)) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 4407727) (leaf 841863304062539150880236142612)) (leaf 475457037097)) (.fork (leaf 57629541) (leaf 100617059360903)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 577) (leaf 123705863954585)) (leaf 58384743)) (.fork (.fork (leaf 4440573) (leaf 935920755438411884356153589818)) (leaf 44535523156041))) (.fork (.fork (.fork (leaf 4243835) (leaf 140204578824383)) (leaf 451160662759)) (.fork (leaf 55056939) (leaf 70926889607285)))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 132506789388457)) (leaf 46843117578)) (.fork (.fork (leaf 4555249) (leaf 1138976170883411369896697167948)) (leaf 62129856913511))) (.fork (.fork (.fork (leaf 4309361) (leaf 817101480593356630685620125706)) (leaf 472101184289)) (.fork (leaf 57105189) (leaf 97318390276241))))) (.fork (.fork (.fork (.fork (.fork (leaf 655) (leaf 124802288115811)) (leaf 42686259806)) (.fork (.fork (leaf 4489697) (leaf 1049843277800734667185862017064)) (leaf 57731273482279))) (.fork (.fork (.fork (leaf 4276531) (leaf 732911281978543932467369525284)) (leaf 461630923525)) (.fork (leaf 56187573) (leaf 91818818592899)))) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 138005018599603)) (leaf 53689057392)) (.fork (.fork (leaf 53762445) (leaf 1228113899115946189564484649072)) (leaf 68727597867061))) (.fork (.fork (.fork (leaf 4407791) (leaf 866625126424957557949212508190)) (leaf 24740957921293)) (.fork (leaf 58039191) (leaf 105015642808479)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 112707257376845)) (leaf 58384681)) (.fork (.fork (leaf 4424161) (leaf 911196409186092209084383756336)) (leaf 35737416605737))) (.fork (.fork (.fork (leaf 4243755) (leaf 139104127393965)) (leaf 437334549187)) (.fork (.fork (leaf 54499815) (leaf 1252872095844639916863203786938)) (leaf 69826975162455)))) (.fork (.fork (.fork (.fork (leaf 681) (leaf 129207986053219)) (leaf 43488321625)) (.fork (.fork (leaf 4506057) (leaf 1084509830362490931463398277174)) (leaf 62127843418129))) (.fork (.fork (.fork (leaf 4292929) (leaf 747768376060085868192602603534)) (leaf 464584073995)) (.fork (leaf 56515293) (leaf 96210421866511))))) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 123709622509721)) (leaf 40132468775)) (.fork (.fork (leaf 4456945) (leaf 990414901474535384244131266576)) (leaf 52232641470487))) (.fork (.fork (.fork (leaf 4260143) (leaf 141304224751841)) (leaf 455590388467)) (.fork (leaf 55794309) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 134702591025205)) (leaf 49796268086)) (.fork (.fork (leaf 5014111) (leaf 1188490447982663666200514658400)) (leaf 66527500754985))) (.fork (.fork (.fork (leaf 4407711) (leaf 831958574674898568059919335440)) (leaf 475188568873)) (.fork (leaf 57449295) (leaf 99517816021045)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 122606218076303)) (leaf 58384725)) (.fork (.fork (leaf 4440533) (leaf 931005867666333557036501631032)) (leaf 44531361898505))) (.fork (.fork (.fork (leaf 4243821) (leaf 140204577906811)) (leaf 450892194535)) (.fork (leaf 55024167) (leaf 70926889607261)))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 132506252353741)) (leaf 45636067449)) (.fork (.fork (leaf 4538769) (leaf 1138976170883411369896294056012)) (leaf 62129856897071))) (.fork (.fork (.fork (leaf 4309293) (leaf 812149115899509319876720771140)) (leaf 470758843163)) (.fork (leaf 57072417) (leaf 96218610196615))))) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 124801482793059)) (leaf 42548682827)) (.fork (.fork (leaf 4489617) (leaf 1049828770395719859609753681960)) (leaf 56631493189671))) (.fork (.fork (.fork (leaf 4276489) (leaf 688339999733882083300511727622)) (leaf 460288582399)) (.fork (leaf 56154801) (leaf 88521357598865)))) (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 138004481728715)) (leaf 52883652708)) (.fork (.fork (leaf 53582199) (leaf 1208304440598833875863278780520)) (leaf 68727060930605))) (.fork (.fork (.fork (leaf 4407763) (leaf 851768033450251791294456725528)) (leaf 11545476112387)) (.fork (leaf 58006419) (leaf 105015105871919))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 114912724033613)) (leaf 58384695)) (.fork (.fork (leaf 4432411) (leaf 921101138278652443468940214356)) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 4243789) (leaf 139105067163771)) (leaf 444985893593)) (.fork (leaf 54696447) (leaf 70926621122665)))) (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 131404458745903)) (leaf 44562194537)) (.fork (.fork (leaf 4522465) (leaf 1129071441495734758279226654792)) (leaf 62127843434573))) (.fork (.fork (.fork (leaf 4292989) (leaf 767577834835439091427274276902)) (leaf 467671458581)) (.fork (leaf 56892171) (leaf 96211495673895))))) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 123710025162911)) (leaf 41743278143)) (.fork (.fork (leaf 4473271) (leaf 1010214688548219814063071363096)) (leaf 56628540203047))) (.fork (.fork (.fork (leaf 4260199) (leaf 668530539777937239348428750854)) (leaf 457201197817)) (.fork (leaf 55974555) (leaf 85218258296859)))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 136905372803273)) (leaf 51407077454)) (.fork (.fork (leaf 5218911) (leaf 1188499817268455153417690808416)) (leaf 66528440279127))) (.fork (.fork (.fork (leaf 4407743) (leaf 841863304062557166928214392852)) (leaf 476933612333)) (.fork (leaf 57662313) (leaf 101716973658265)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 601) (leaf 123709085556937)) (leaf 58384765)) (.fork (.fork (leaf 4456857) (leaf 945862961526514563876414799934)) (leaf 48934106603593))) (.fork (.fork (.fork (leaf 4260105) (leaf 140204713140347)) (leaf 452503003883)) (.fork (leaf 55417431) (leaf 70927023743041)))) (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 133606032564323)) (leaf 47380054034)) (.fork (.fork (leaf 4563499) (leaf 1143928535577249675705230409806)) (leaf 65427854778423))) (.fork (.fork (.fork (leaf 4325697) (leaf 827006209980988204657079271438)) (leaf 472369652513)) (.fork (leaf 57252663) (leaf 97318524526761))))) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 125907840344261)) (leaf 42951385169)) (.fork (.fork (leaf 4489723) (leaf 1059748007188411278803332268172)) (leaf 61027123585067))) (.fork (.fork (.fork (leaf 4276553) (leaf 742796666782183246296282071052)) (leaf 462973264647)) (.fork (leaf 56335047) (leaf 95111849812011)))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 138005152948451)) (leaf 54225993848)) (.fork (.fork (leaf 53942691) (leaf 1228113899115955198964373520496)) (leaf 68727732084829))) (.fork (.fork (.fork (leaf 4407803) (leaf 866625127531766708720460546078)) (leaf 34637770743823)) (.fork (leaf 58203051) (leaf 109412615250051))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 112707257344075)) (leaf 58384669)) (.fork (.fork (leaf 4424105) (leaf 911196408632676376074215096368)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 4243741) (leaf 139103322218701)) (leaf 435857973953)) (.fork (.fork (leaf 54483429) (leaf 1247920940039696207939779362936)) (leaf 69826572574823)))) (.fork (.fork (.fork (.fork (leaf 679) (leaf 128108474425541)) (leaf 43354087511)) (.fork (.fork (leaf 4506025) (leaf 1084492905179650891422031331382)) (leaf 62126769446957))) (.fork (.fork (.fork (leaf 4292893) (leaf 747768376060085868192602570766)) (leaf 464449839883)) (.fork (leaf 56498907) (leaf 95119232573485))))) (.fork (.fork (.fork (.fork (.fork (leaf 625) (leaf 123709622493337)) (leaf 38655893521)) (.fork (.fork (leaf 4456929) (leaf 990405230067978467210733617168)) (leaf 51132995575837))) (.fork (.fork (.fork (leaf 4260137) (leaf 141304224686305)) (leaf 455456154355)) (.fork (leaf 55777923) (leaf 76425118900227)))) (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 134702322327605)) (leaf 49259331630)) (.fork (.fork (leaf 5014110) (leaf 1158785629363652716749034520660)) (leaf 66526426882121))) (.fork (.fork (.fork (leaf 4407687) (leaf 827006209981051255601953849358)) (leaf 473980461859)) (.fork (leaf 57432909) (leaf 99517815234611)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 120407194820635)) (leaf 58384719)) (.fork (.fork (leaf 4440525) (leaf 931005867666333557035696324664)) (leaf 43433863553039))) (.fork (.fork (.fork (leaf 4243805) (leaf 140202833862815)) (leaf 448073278175)) (.fork (leaf 54876693) (leaf 70926889590849)))) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 132503030849709)) (leaf 45501833335)) (.fork (.fork (leaf 4530727) (leaf 1138971334737397541162416439372)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4309291) (leaf 792339658304644129070137147440)) (leaf 470624609051)) (.fork (leaf 57056031) (leaf 96217938911367))))) (.fork (.fork (.fork (.fork (.fork (leaf 647) (leaf 124801482776643)) (leaf 42414448713)) (.fork (.fork (leaf 4473321) (leaf 1025081454921766890906921844766)) (leaf 56630687948871))) (.fork (.fork (.fork (leaf 4268551) (leaf 688339998553290462583100424198)) (leaf 460154348287)) (.fork (leaf 56138415) (leaf 87421443301511)))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 138004481728683)) (leaf 52212482138)) (.fork (.fork (leaf 53565813) (leaf 1208302022488926717672722595944)) (leaf 68726792233005))) (.fork (.fork (.fork (leaf 4407759) (leaf 846815668756404478836625522758)) (leaf 7147429601283)) (.fork (leaf 57842559) (leaf 103915996749877))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 113810124955783)) (leaf 58384693)) (.fork (.fork (leaf 4424189) (leaf 911196409186092210184164016176)) (leaf 35738356211759))) (.fork (.fork (.fork (leaf 4243765) (leaf 139105066262651)) (leaf 443509318355)) (.fork (.fork (leaf 54680061) (leaf 2832537685053138941085243776625896084418019386)) (leaf 70926621089857)))) (.fork (.fork (.fork (.fork (leaf 1105924) (leaf 130307766132963)) (leaf 44025258081)) (.fork (.fork (leaf 4522393) (leaf 1124119076801887445821395845190)) (leaf 62127843434569))) (.fork (.fork (.fork (leaf 4292987) (leaf 767577834835439091427274178582)) (leaf 467537224469)) (.fork (leaf 56875785) (leaf 96211495673871))))) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 123710025097375)) (leaf 41206341687)) (.fork (.fork (leaf 4473257) (leaf 990414902064898750246649167888)) (leaf 56628540153895))) (.fork (.fork (.fork (leaf 4260191) (leaf 653673446877058986333161201670)) (leaf 457066963705)) (.fork (leaf 55958169) (leaf 85214231765019)))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 136904298930329)) (leaf 51004375112)) (.fork (.fork (leaf 5218380) (leaf 1188499817268455153417153937504)) (leaf 66528305913909))) (.fork (.fork (.fork (leaf 4407735) (leaf 841863304062557165278745624596)) (leaf 476799378221)) (.fork (leaf 57645927) (leaf 101716973494325)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 123709085556881)) (leaf 58384761)) (.fork (.fork (leaf 4456849) (leaf 940910596906454227163330347068)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 4243837) (leaf 140204578857083)) (leaf 452368769771)) (.fork (leaf 55401045) (leaf 70927023349823)))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 132507057627309)) (leaf 47245819920)) (.fork (.fork (leaf 4555257) (leaf 1138976170883411369896697168012)) (leaf 65427317923927))) (.fork (.fork (.fork (leaf 4325661) (leaf 822024830477183337389646970892)) (leaf 472235418401)) (.fork (leaf 57236277) (leaf 97318524526737))))) (.fork (.fork (.fork (.fork (.fork (leaf 657) (leaf 125906229502117)) (leaf 42817151055)) (.fork (.fork (leaf 4489713) (leaf 1054795642494563965795006758954)) (leaf 57731273482311))) (.fork (.fork (.fork (leaf 4276533) (leaf 737863646672391243276268879882)) (leaf 461765157637)) (.fork (leaf 56318661) (leaf 95111044505643)))) (.fork (.fork (.fork (.fork (leaf 4227437) (leaf 138005018599635)) (leaf 53823291506)) (.fork (.fork (leaf 53926305) (leaf 1228113899115955198962762645616)) (leaf 68727732019293))) (.fork (.fork (.fork (leaf 4407799) (leaf 866625127531766708720460480542)) (leaf 29140078338053)) (.fork (leaf 58186665) (leaf 107211444477955)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 112707257475149)) (leaf 58384685)) (.fork (.fork (leaf 4424165) (leaf 911196409186092210183895384112)) (leaf 35737416622125))) (.fork (.fork (.fork (leaf 4243757) (leaf 139104664461493)) (leaf 437468783299)) (.fork (.fork (leaf 54516201) (leaf 1257824460501553204927940493436)) (leaf 69827109511271)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 130303738617901)) (leaf 43756789853)) (.fork (.fork (leaf 4506061) (leaf 1104319288916514748262704857150)) (leaf 62127843418185))) (.fork (.fork (.fork (leaf 4292945) (leaf 757673105447744466510940487698)) (leaf 464718308107)) (.fork (leaf 56531679) (leaf 96210421899279))))) (.fork (.fork (.fork (.fork (.fork (leaf 633) (leaf 123709890896077)) (leaf 40266702889)) (.fork (.fork (leaf 4465183) (leaf 990414902064898750246514917392)) (leaf 52232775720983))) (.fork (.fork (.fork (leaf 4260161) (leaf 141304358904033)) (leaf 455724622579)) (.fork (leaf 55810695) (leaf 85214097530891)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 134705544077493)) (leaf 50064736314)) (.fork (.fork (leaf 5021748) (leaf 1188499817268446144018875940960)) (leaf 66527500755017))) (.fork (.fork (.fork (leaf 4407723) (leaf 836910939368709852820780105746)) (leaf 475322802985)) (.fork (leaf 57465681) (leaf 100616656707719)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 122608365592731)) (leaf 58384727)) (.fork (.fork (leaf 4440547) (leaf 931005867666333557036501762104)) (leaf 44535120453641))) (.fork (.fork (.fork (leaf 4243829) (leaf 140204578791547)) (leaf 451026428647)) (.fork (leaf 55040553) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 132506789159081)) (leaf 46173003905)) (.fork (.fork (leaf 4538777) (leaf 1138976170883411369896696709196)) (leaf 62129856897103))) (.fork (.fork (.fork (leaf 4309323) (leaf 817101480593356629586108497930)) (leaf 470893077275)) (.fork (leaf 57088803) (leaf 97318390046765))))) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 124801751244899)) (leaf 42682916941)) (.fork (.fork (leaf 4489631) (leaf 1049843277800703140339202981928)) (leaf 57730333745161))) (.fork (.fork (.fork (leaf 4276521) (leaf 703197093815532109814848192524)) (leaf 461496689413)) (.fork (leaf 56171187) (leaf 89619258433539)))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 138004750229731)) (leaf 53286355050)) (.fork (.fork (leaf 53746059) (leaf 1223161534422098876556561989742)) (leaf 68727329169461))) (.fork (.fork (.fork (leaf 4407779) (leaf 861672762837928402911926845516)) (leaf 22541129293829)) (.fork (leaf 58022805) (leaf 105015105904687))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 117110136316053)) (leaf 58384705)) (.fork (.fork (leaf 4440493) (leaf 926053502972490749277473783862)) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 4243795) (leaf 139105067229307)) (leaf 445120127705)) (.fork (leaf 54843921) (leaf 70926621139061)))) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 132503030833297)) (leaf 44964896879)) (.fork (.fork (leaf 4522493) (leaf 1129071441495734758279360872520)) (leaf 62129454243881))) (.fork (.fork (.fork (leaf 4301323) (leaf 792339655980340863884071403552)) (leaf 467805692693)) (.fork (leaf 56908557) (leaf 96211495673899))))) (.fork (.fork (.fork (.fork (.fork (leaf 643) (leaf 123710025212121)) (leaf 41877512257)) (.fork (.fork (leaf 4473289) (leaf 1010224359954776731096469012504)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 4260209) (leaf 668530540958528860065840054278)) (leaf 457335431929)) (.fork (leaf 55990941) (leaf 86322064891931)))) (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 136905641074869)) (leaf 51809779796)) (.fork (.fork (leaf 53002939) (leaf 1193447346517305449837751713954)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 4407751) (leaf 846815668756404478286534066198)) (leaf 478275953455)) (.fork (leaf 57809787) (leaf 101717107974297)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 123709085573325)) (leaf 58399683)) (.fork (.fork (leaf 4456863) (leaf 950815326183454880137596502112)) (leaf 48934106603603))) (.fork (.fork (.fork (leaf 4260113) (leaf 141302345490649)) (leaf 452637237995)) (.fork (leaf 55433817) (leaf 70927023808577)))) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 133606435217507)) (leaf 48453926946)) (.fork (.fork (leaf 4972590) (leaf 1153833264669805403740172337234)) (leaf 65427854876711))) (.fork (.fork (.fork (leaf 4325755) (leaf 827006209981051255051862458382)) (leaf 473711993635)) (.fork (leaf 57269049) (leaf 99513654485043))))) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 125908377247941)) (leaf 43085619283)) (.fork (.fork (leaf 4497955) (leaf 1064685864255900868649226977326)) (leaf 61029808201775))) (.fork (.fork (.fork (leaf 4276569) (leaf 747749031476021552104815771662)) (leaf 463107498759)) (.fork (leaf 56351433) (leaf 95115071037483)))) (.fork (.fork (.fork (.fork (leaf 4227457) (leaf 138005287166179)) (leaf 54494462076)) (.fork (.fork (leaf 54303183) (leaf 1242968575382764907675556429942)) (leaf 69823350956079))) (.fork (.fork (.fork (leaf 4424081) (leaf 886434585716887172541300916262)) (leaf 34637770743847)) (.fork (leaf 58219437) (leaf 112706183602251))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h ori sub fit),(bLLLLR h ori sub fit)⟩,⟨(bLLLRL h ori sub fit),(bLLLRR h ori sub fit)⟩⟩,⟨⟨(bLLRLL h ori sub fit),(bLLRLR h ori sub fit)⟩,⟨(bLLRRL h ori sub fit),(bLLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bLRLLL h ori sub fit),(bLRLLR h ori sub fit)⟩,⟨(bLRLRL h ori sub fit),(bLRLRR h ori sub fit)⟩⟩,⟨⟨(bLRRLL h ori sub fit),(bLRRLR h ori sub fit)⟩,⟨(bLRRRL h ori sub fit),(bLRRRR h ori sub fit)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h ori sub fit),(bRLLLR h ori sub fit)⟩,⟨(bRLLRL h ori sub fit),(bRLLRR h ori sub fit)⟩⟩,⟨⟨(bRLRLL h ori sub fit),(bRLRLR h ori sub fit)⟩,⟨(bRLRRL h ori sub fit),(bRLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bRRLLL h ori sub fit),(bRRLLR h ori sub fit)⟩,⟨(bRRLRL h ori sub fit),(bRRLRR h ori sub fit)⟩⟩,⟨⟨(bRRRLL h ori sub fit),(bRRRLR h ori sub fit)⟩,⟨(bRRRRL h ori sub fit),(bRRRRR h ori sub fit)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr_0 : ReplayFast.Prog := (q (ReplayFast.packedGroup 4 0x59c0b4853107d614ba2c9c009002a001c00984390092087c0ff81f903e60b8c2c981f704f611c40fe849b05e20a022c7c1e703c2163a2cac0010012000c00780070026001400883a7075a0ebc21b84390862057c01181630472012c117816702d60bcc17a830907820eec25d805101a60204070806f00ee037c25b84d1099e0dbc1cd85188b27002400a8007002610e4024821f03fe07e40f982e303ee09ec176848f04fd1646000800b0006003c003801300220ea41d3843108820e8c1db83b307e2106400b815f007a058c12c825d04be05bc0b8828502e605dc0bd82890442059c0b48181051a0a2c130817d07c20fb40bc8175050e0a0c12d8409083614ac07f811b026a0434093813f01ce043c094812b026614b429c83f3049a15d422584450a7614f22c7c007002610d421b81d7059e077c13a82d5088a09da2c6c0010012000c0078007002600141d683af086e10e40af802302c6012c117816705e60bd417d83090b1a02cc05384d1099e0e6c2c784b700de036c04080e100ce035428c83970979163e00080090006003c0038013000a0eb421b843902be058c11c804b02ce05ac17982fb0612101c1ca84bd0a3201cc04080668b1b0004001800f000a0ebc0af81630472012c0b3816b05e60bd417d83090106021c25b84070979) (ReplayFast.packedGroup 3 0x2859306020c0c2ca858c8b2700040058003001e001c009800500220ea41d383ad086610c422083a3076e0fec1d983f10826106400b815f007a058c025825904ba097c131826704d209cc13c816f02e20a140b9817702f60a240bf8183052206440cb829d033a0a94110816702d2164c16e858f039e0b1c0e381bf036e06bc0d382ad054e067c14f819903260a4c0c28181051a0a2c0be817902ea0a1c141825b0812106c1d88525023604d4093813f021e04a409581330b2e11ac210826b062209841f083ed07b214e42968591049a15d41f983c1089214f22cbc3b30832005c0af81630442))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_0 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_0).2 = 0x1000200002000000040008204008000010080000000020500400021000200 := by rfl
theorem last_0 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000200002000000040008204008000010080000000020500400021000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_0 ok_0
set_option maxRecDepth 65536 in
private def pr_1 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x16540de82b7036a0ac413781ad0846166c2c88313025209b409f841f085604e42b2459d84f216742cf82da8b2b0004001800f000a0ebc183801902c2008c0b18239009608bc0b3816b05e60bd418485950602088c2c6858f06fe133c05380dd0166038404180d1096e100425845958006003c0038005075a0c1c209827304f2012410f81ff0b2a0c842cd81ad036a06f40e282c5039a167416d859f03ee0ba40fe820105e2082410a821d0b4216641bf83810b2e0cd426145a18002002400a8003001e001c0098005075a10dc21c841302c200d40b18239009609cc13c804902ce05ac17a830d043e07fc0fc847109160dcc14084930936125c13d827705c60b7416a81df03ae073c16381c7057216842d1846b048a108c13e826f06f213b22d1c4190076092c2c88129027e04e42b484270ad916860028161008e058c0b3830904ae12a428d837904f9167e0038013086a10dc21c827903e60b8416e827b08ba117c13a8277059a0b540ef459b8002002c001800f000e004c002801107520e9c219843108820e8c1db83fb07660fc420c801702c200f40b1804b04b2097412f826704d205bc0b8828502e605dc0bd828902fe060c0c4818f032a0a6c0cd82a30442059c0b481a505560a940ce829d032e06440c5818503020a34145817d02f205d4143828304b6102420d83b10a4a03fc08d8135021a049c09f80e7021e04a409581330b2211ac210826b062209841f083d907da14e4296824d07e615d422484450a7a0f0429d45978012001400883070832006c0b08023005200ec0238163049608bc0b3830903e207d42cb82010412083c1088213098a130c26983bf0652089412b839f0742166c13e846b0b220404094810d027e038c07781390b3e08d42d085a30ada109c2b445a38002002c001800f000e004c1d383ad086e10cc22083fb0766005c0138221085a10ac20a84e10a4213642a580590466020403584aa8b4300040058003001e001c00983a7075a10dc219844107f60ecc20c801702c2009c016803b02c608e4110824b02d608f418d856909b210b4215841500b21484040854b00d608cc255459f8002002c0078007002611041fd83b30832005c0b08027005a00ec0b1823900960884125816b05e60c3426d823d0ad210b4215841509be14842a5823309ca12ac06380cf0169166e0048015000e004c21c8049043e07fc17382e905da0b8413f848f04f5165e0048015000e004c21c81fd05d607dc13f82e1091e09ea2cec1e503be16722c8c3b30832005c0b081630442059c0b4852f07d614c22cac00100120054001800f000e004c00283ab075a0ebc18384350872005c0b08023004e00ac01c803b02c608e40258221049608bc0b3816902d60bcc17a830d05f60c242c68329065a0ce41a0835f066a163c24a837f08e2133c03b80a7018a020405980cf00aa016c03080690106022c04b80b5017a165425b84c909560ffc200832308c2143411984d5073e0d8c28e824909f208ec26e458f80020024001800f000e004c00283ad075e0c1c21b843902c2008c0b18239009608bc0b3816b05e60bd41848593099e0bfc2c7808100aa019c2c8851906de12da2c9c0010012000c0078007002600141d683af086e10e40b081630472012c0b3816b05e60bd41848077014e02040598067010614641b784b68b1b000400580090006003c0038013000a0ea41d383ad075e0c1c21a8437087210cc218844107460edc1fd83f1082605840108023006e00ec02381630472012c12c825d04be099c134827304f205bc0b8828502e605dc0bd828902fe060c0c4818f032a0a6c0cd82a3034606ac125822f02ce05a40b582f305ea0bec184858d0b260204037807500ee01fc25b84d1099e091c1b783ff08020c8c12b837f045a0cf418585190a3e026406580b3019e02a405580ad017216542648461071e0e3427f859705ba079c0f0859b04de167c15882b9038e0b1c0e781d7059e077c13a82d5088a09da2cfc003001e0eac1d984190076092c2cf85a1083e102c2b58533020a043407245a18006003c1d583ad0076092c136833309fa138a2cfc039049210ac271826c8b3705840b18169081e166a2cec007002610d421b81d5059a077413a82d3088a09da2cdc3b30832005c0b0803b02c608e4110824b02d6108c297811d0252049c09f81150272158420685668b33002400a8049043e07f417682f104fe127414045978012005400380130872012410f81ff03f207cc17181f704f60bb4247827e8b2b000c007800700260ea421c843102c2058c0b3816907c6131a2c9c0010012000c0078007002600141d683af060e10dc21c816102c608e4025816702d60bcc17a830900a601540338591096e0dbc28c837f0702130a2c8c0010012000c0078007002600141d483ad060e10dc21c843102c2008c0b1804b045e059c0b482f505f60c2404180c30166033c05380bb09a2133c1bf830b0a320e6426483e3098d163600080090006003c0038013000a0eb41d78307086e10e40b081630472012c0b3816b05e60bd417d83090b1a0dfc2c7808100ce14641b78373096e12f406d80e101a9163e0008003001e00141d7830702c2058c11c804b02ce05ac17982f505f60c240378073096e101c25e458d800a0c1c0b0802302c608bc0b38309099e130403b808100a5) (q (ReplayFast.packedGroup 4 0x97c133826902de05c4142817302ee05ec144817f030606240c781950536066c15181a3035608bc0b383090b2a167c238859d036a0ac40d682ab0b360c4c180830f04da164c135842b09a2108412b85a28b3b000c00783ad082605840b1823904e601240b5821f03fe167c1b781bd038a0b140e6859d03ee0ba40fe820105e2085410e85a08b3f00040048003001e001c0098005075a0ebc21b8439082605840b1804b04e6059c17982f50612167c2c685990a3207dc033859d0102073403782c5096e071418081bd0b3606d40d6458d8006003c0028011075a0c1c20981610046011c0b18273009208bc0b38169043e0c240ff837f0b1a0c042cd81ad036a06f40e282c5039a16740fb82e903fa0bb4100827f041e120c242848109a6095c1cf827d08d612242c88587023a049c08c458d8002000c0078005075e0c1c0b0802302c6012c117816705e60bd418484b7099e020c05980a68b3f000c0078005075a0c1c2098161004600dc0b1823904e608bc0b3816b0612091c19083230b3e071416281cd0b3a07dc0fe859904020dfc10784ce8b3f00040058003001e001c00983a9074e10cc21883a3076e0fec1f884190076096412e825f04ce09a40b78171050a05cc0bb817b051205fc0c18189031e065414d819b0546068c0d581b30496) (ReplayFast.packedGroup 1 0x2002c00480150006003c0038013000a0ea41d38307086610c41d183b707f60fc40b08023008e058c025825904ba)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_1 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_1).2 = 0x1000200002000000040008204008000010080000000020500800021000240 := by rfl
theorem last_1 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000200002000000040008204008000010080000000020500800021000240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_1 ok_1
set_option maxRecDepth 65536 in
private def pr_2 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x103c2b045958002002c00480150006003c003801307560ea41d38433086211041d183b707f60f4c1d983f10832057c0108035008e058c12c825d04be099c134816f02e20a140b9817702f60a240bf81830312063c0b381690b2211c42ca81030242050c086812702a6039407b8119029615bc2c9848708d6091421284230b0e09f42d08257093e0e1c15285330a2614540ce822d07f20ce41ef829d099a0a5413245958002002c001800f000e004c1d483a7086610c41d183b707f60fc4025825904ba097c133826902de163c2cd8185031606440cb829d033a0a94156826b061e0c442cc859505060984143828f02ea0a2c0be81788b1f00040058009002a000c0078007002600441d483a7075a10dc21c8433086211041d183b707f60fc4209815f006a011c0b1825904ba097c133826904e609e40b78171050a05cc0bb817b051205fc0c18189031e065414d819b054601240b38169043e07fc0fc859108e203fc08d8135021a049c09f80f7023204a4095859308d6091421284230842163c0fe82ed040209fc10d8483091e1234242848104f609dc2b782e3090e0b742c382d50b1a095c0ef82e903ae09f40e78387058e144c28a81c706ce0dac135826f05560ae40da81ac8b1f00040058009002a000c007800700260ea41d383ad086a10dc21c843308620e8c1db83fb07e2104c0af816304b2097412f826704d209cc13c816f02e20a140b9817702f60a240bf81830312063c0ca829b03360a8c0d181ab0366059c2c782d90b2211c40fb81f305ba163413b848d08be111413f827b04ea0b7c17081f505ce0b6c175827d03ca08041cf838703be086c28a82cd06d6073413782c5038a0ada2c6c0010016000c007800700260ea41d383ad086610c41d183b707f60fc4209804b04b2097412f826704d209cc0b78171050a05cc0bb817b051205fc0c18189031e065414d819b05460b540ef81d70b2e073c0e682c7058a071c0e281bf037a06dc0da81af035a168415582a504d60674188829d0b2a065c1308191051a062c0c245918002002c001800f000e004c1d483a7075a10dc219843107460edc1fd83f1082600d4025825904ba097c133826904e609e40b78171050a05cc0bb817b051205fc0c18189031e065414d819b054601242c882770b1a167416e82d503be075c0e782c7038e06fc0db81af0b3e164c2358245084a108c21085a1054a067414e81970322062c0c28181051a0a2c0be817902ea0a1c141859901fe04d4086813f01ca04ac2d1828105e207f40fb8597039a0b140e281bd036a06b4155826b0622165413045a38006003c1d583d30766106424984910a651686001800f075a104c0af816304e601240b3821f03fe069415681ad04d606d40de82b9038a0afc13782c504e207342cb81f705d207f413e820106da0d9c1b5821b0a21167e000800b0006003c003801307560eb421983fb07a60ecc1f884130832099c134827300920404094814b021a04fc0a980e5026a050c2cd8185031606440cb829d033a0a940d281ad036a06f40e282c5039a165c0fb81fd05e20a0424984910a6516760048015000e004c21c8049043e07fc0fc81f305c607dc13d81fd09360bc4140458d80020024001800f000e004c0028011074e0eb41d78437087210c40af802302c6012c117816705e60bd41848301060616341e084bb00a2034c04080e100de01dc06f84b709a20e5428c459b8002002c001800f000e004c1d483a708620e8c1db804b04b2097412f816f02e20a140b9817702f60a240c0828d051605f40bc8175050e0a0c2cc82f70b2a09822ccc01107a6106400b822104b6102420d85248b2f001c0098435087209e40ea82cd03ba09d4169845d05b60b8413d45958022005c0af8163044205a41f083dd07da0f5429a45938766106400b815f02c608840b381690a5e0fac29845918002002c00480150006003c0038013000a00441d483a7075a0ebc21a8439086610c41d183b707f60f4c1f884130832005c00d815f007a058c11c804b04b2097412f826704d209cc13c816f02e20a140b9817702f60a240bf81830312063c0ca829b03360a8c024822102ce05ac17982f505f60c242c782d908ee123424b845f088a11cc140827b04ea0bc416f81fd03ea07dc0fd82eb05c20bbc13f82db040608141b781e5096e077c18082cd039a0b140e281bd036a06b40d282ab054a067414e81970322062c0c28181051a0a2c0be817902ea0a1c141825b08120f6c20d852301fe04d4086813f01d204bc2a083d5044a0ff41308305062212e4135824d0842153a2c7c0010016000c007800700260ea41d383ad086a10dc219843107460edc1fd83f10826096412e825f04ce09a4139816f02e20a140b9817702f60a240bf81830312063c0ca829b03360a8c0d181ab036606ec0e182c30396074c0ed81e305a2077413b82cb088a09d22c6c0010012000c0078007002600141d683af086e10e40af802302c6012c117816705e60bd417d83090b1a02cc05384d1099e0e6c2c784b700de036c04080e100ce035428c83970979163e00080090006003c0038013000a0eb421b843902be058c11c804b02ce05ac17982fb0612101c1ca84bd0a3201cc04080668b1b0004001800f000a0ebc0af81630472012c0b3816b05e60bd417d83090106021c25b84070979) (ReplayFast.packedGroup 3 0x52c0ba8593050e1084141826b061e16622c8c0010016002400a8003001e001c0098011075a10dc21c843308820edc1fd83f10826106400b815f004e00ec01e804702c6099c134827304f20124110824b02ce05a410f81ff03f21644238858f03ee0ba40fe82ed040209fc106821b0906123c2468485090209ec13b82e305ba0b540ef81d7039e0b1c0e381bf036e06bc0d382a7033e0a7c0cc8193031a061c2ca841d084208cc2c98101023a04a40a5810d024e04fc0a980f7022a04e40a181450ade159c2cd8487087a095c25281850a9a09f40c5824d070e064428b819706d60a740ce82a5034a06b40da82b904de)) (q (ReplayFast.packedGroup 2 0xb742c781ad036a06f40e282c5039a0b540ef85968b1f00040058003001e001c00983a9074e10cc21883a3076e0fec1f8804b04b2097412f826704d205bc0b8828502e605dc0bd828902fe060c0c4818f032a0a6c0cd82a30b1e069415582a5033a0a740cb8191031606140c0859b0516050c0be815302f2) (q (ReplayFast.packedGroup 1 0x10e4209827304f216442c781ad036a06f40e282c5039a165c13b845f088a09ec13a82e1059a0b6c0f281de8b2f000c00783ad082609cc13c859103e6) (ReplayFast.packedGroup 0 0x1800f000e004c1d68435086e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_2 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_2).2 = 0x1000200002000000080008204008000010080000000020500400021000200 := by rfl
theorem last_2 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000200002000000080008204008000010080000000020500400021000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_2 ok_2
set_option maxRecDepth 65536 in
private def pr_3 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x7342cb82db0b4207dc17481fd05da0804178820b041e166c2cf828105ba124c248849d0b2a14cc13f81cf01ca0b1c08682bf0202166413e839306f2134426984c906420c2c1f184c7011202cc05084b30b4609c4212853107d614ba2ccc3b30832005c1148165044205a423584690a61166e0048015000a0c1c114802302ca08bc0b3830906fe11c42cd84d308d60e7c13e459d8002002c001800f000e004c21983fb07e2012c1338269034a16741528311033a166414e8185032e06440c5459b800a0c1c114802302ca08bc0b3830903ee166c0fe839f0402083c26945a380120054001800f000a0eb418384130452008c019816504e609e4024822f02ce087c18481ff0486168c2ce81ad036a06f40e282c5039a165c16d81f103ea169c1bf84710b4a080410784d3073e1684174859b08d609f22d0c007002610e413c81f305c20b742d0827a8b370ecc20c801704520594024822102d2087c0ff81f705d20bb413e827f08d2166c2988119024e04722d3c00100120054001800f000e004c1d68439082608a40b2804b04e609e4024816705ea0c3410f859f0b4e0b742ca81cf058e071c15c826f0b520c7c2d0827b05c207dc0fe82ed04020bc410a828109d612741bb827e8b43001c0098435086e117422f827504ee0b3416a81de8b5316a42d081f68b3b00040058003001e001c009801107520e9c219843107460edc1fd83d307660fc420c80170452059412c825d04be099c134816f02e20a140b9817702f60a240bf81830312063c0ca829b03360a8c110816702d2069415582a504d6067420e8421053a065c0c8818b030a0604145817d02f205d4143828304b60f6c2948135027e04a429883eb0a5d16a60008009002a001c009843904520594025804902ce0bd418681f105c207d413d81fb09360a0417782f1042a16941bb84ec8b47000400580150006003c003801300220eb421c843308820fec1d983f10826106400b8229004e00f402281650096099c134827304f208840b4823306220cc42cc8185031606440cb829d033a0a940d281ad036a06f40e282c5039a165c16d81f103ea168c2cf82dd0b2a073c16381c7057216a42d3859d04de168412a846b08d207dc29882e10296055c13d815302ba11f423f845d028605240ad8581049a15cc1f083dd07aa14d22d3c0010016002400a8007002610e422083b707f60ecc20c8017045200c40b28049044205a421184290482103c2978101023a043409380f501ee04542d3856308fa119c13d856f05c2125c0fb828105e207f22d4c015000e004c21c83b30832005c114803502ca01241108169043e07fc1228363063a09bc214840f0a5e040408e810d024e03d408a85a70ac611f4237827b04fa0ba417045a78002002c00a8003001e004c1fd8413005e11ec11f855e8b47000400480150006003c0038013000a00441d483ad060e10d421b8439086611041148023005e05940b6804b046e08bc0b382f305f60c241bf838108e20e142d28201040e083c10b82190b46134c19b831d074213fc27783c9047e12f427384470a020174040807a8b4b002400a8007002610e40fe82eb03ee09fc170848f04f5168e0048005060e08a40118165045e059c184820f042e134c1d084f08b370044114816502d2120c2528485090212242c345998002002c001800f000e004c1d483a708620e8c1db825904ba097c0b781810b320a2c20d817d04b605e41418175050d1676001800f000a0eb418384130452008c0b2827304f208bc0b38309037a071416281cd03aa07740f182d90b2e0b6c0f881f50b3a0dfc1c2859b04fa0d9c1cf84d30a26031406780c08b37166c17384f103fa085c100459d8006003c1d6841304e609e42cf82dd0b2a073c16381c7057209bc2d082e704fa0d9c1b6859c8b2f07940ef85968b430004004801504520594025804902ce0bd4186821f03fa0bb410082f1042a0a04276849d06ee09fa2cfc009002a001c00984390092087c0ff81f903e60b8c0fb827b03fa126c17882808b2b079c0f085948b3b000411481650096059c17a830d06d6144427680b1016602422cdc009002a001c0098005060e10e4114802302ca08bc0b3830906fe11c41d084d3041e08040fe82eb05ce09fc16f848f04f51666000800b0006003c003801300220ea41d3843107460edc1e98419002e08a40b2825904ba097c0b78171050a05cc0bb817b051208840b48181051a0a2c130817d07c20f741f683d502f214d40ba812b050e04fc14181350a52096a2cbc007002610d421b81d5059a077413a82d3088a09da2cac007002610d421b81d7059e077c13a82d5088a09da2c9c3b30832005c114803b02ca0884125816702d2159409c813f025214c41f5852e8b2300ac11d84de8b1f000c007800700260e9c1d68437086608a4014816d046e08d426b458d80020024001800f000a0ebc183822900460594025822f02ce0bcc17a82fb0612163405980a709a2133c1bf858f072e0e5425e84b701aa038406d458f80020024001800f000e004c0028011075a0c1c21a8437087208a40b2816d009608dc0b382f305f60c2428c8067010201cc03d84bd088e14022c6c0010012000c00780070026001400883af060e10d421b822902ca05b4025823702ce0bcc17a82fb0612020c0438095096e12f4223837b0a01) (q (ReplayFast.packedGroup 4 0xc007800700260ea41d383ad086610c41d183b707f60fc4209804b04b2097412f826704d209cc0b78171050a05cc0bb817b051205fc0c18189031e065414d819b054616742cb81cd058a07140de81b5035a0aac2cd8421061e09aa2cdc0010016000c0078007002600141d483a7075a0ebc183843308620e8c1db83fb07e2104c1148023006e00e40b2804b04b2097412f826704d209cc0b78171050a05cc0bb817b051205fc0c18189031e065414d819b0546068c0d581b3037608bc0b382f305ea0c242cd858d079e0f1c1e884cf00ee029c04080b300b2016c041858f096e091c2cb81cd058a071415e81bd056216842cf859304da09242168591066609c22d0c001000a0c1c1148023005a0594025822f02ce0bcc184859d0b3616341e783c7099e037407080d1047a106c2584597800a0c1c114802302ca09e411781670612166c2c683cf099e083c10081fd03ee165c2d082da8b3f0004001800f000a0ebc1838229004600dc0b2804b045e059c17982f50612166c2c683cf099e029c0598083096e091c20f842b0b25166e180859d8002002400a8003001e001c009800507560ea41d68307087210c41e983b30826106400b822900460594025827304f20124110822f02ce05a417a82fb043e0c240ff859d035a06d40de81c5058a) (ReplayFast.packedGroup 0 0x10016)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_3 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_3).2 = 0x1000200002000000080008204008000010080000000020500800021000240 := by rfl
theorem last_3 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000200002000000080008204008000010080000000020500800021000240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_3 ok_3
set_option maxRecDepth 65536 in
private def pr_4 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x6f40e282c5039a07540ee80490442092c10f859102d209fc17681f705c207ac2cc82770b160b4c16a849303d2077c16f81d705ce073c16381c7037e06dc0d781a7054e067c14f82970b2a095c1c5827d08d611a42988129027e04e42b484270ad91656001800f000a0eac1a183b30832005c0108023044208bc2c8816702d20c242698597045a0d4c0b5823902be058418583d304ca14cc1f783e901ca04dc086813f020204b429683e50a851666000800b00120054001800f000e004c1d483a7075a10d4219843107460edc1fd83f10826096412d825d04be099c134827302de0a0c143817502f205f41458181030a062c0c88197053a067415281a5035a06d40de81c5058a07340248497088a0a0413a82f1059a0bac0ef81f503ca0b7c0f445978002000c00780070026001400883a7068610dc218801700960884179859102ce0c2417d8597097a12ac1e0835109760d54285458f8002002400a8003000a0d0c00b80210046012c110822f05e616440b3830905f6122c1c883750b1e0c842c984d3045a166425e80870166027405180af0b2e12ac1a8850b0a0a0d541a3815f02d608e22cbc007000a0d0c00e804b0b22059c17d834f044e142c1a084b88b33000c00780070026001400883a7068610dc2188017003a012c110859102ce0bec1e0859906b20d541a0815f097608e4028816b010201ac038807d0a0a0d1c2558227097116660028343002e08842cc808100d601f42858351069e12aa2ccc0010006003c0038013000a0e9c1d68343086e10e421984310882009c014802b0086012c179830d0b22059c184805100b2016c031806509760c2c1e782ff05fa058411c816b0b320d4411983470a1602bc06480b3019e023404d80bd09b6146c11a837909b208ec19784ff09aa1384129835b0a1d16660028343002e007402582210b22059c17d85990a16032406780b5016e12ac11384b88b3300040058009002a000c0078007002600141d483a7075a0d0c21a8439086610c41d183b707f60fc42098017005a00f412c825b04ba097c133826904e605bc141828702ea05e40be828b030206140c58191032e0a740ce82a5034a06b402482210b22059c0b4830906d209341a784ab013a02d405980cf0136032428d850908c20ddc11e834d0b3209ec2cb840b082a09b415981bf038e0b1c0e781d703be07940f482df0b2a125c222828104ea0bc416781fd03c207dc0f382e103d516560038013086e0ecc20c801700760124110824b043e07fc2c8816904ee165416a81eb05c20ba413e846b08d212a42988569025204fc09c45998002002c00480150006003c003801307520e9c1d68435086e10cc21883a3076e0fec1d983f10826106400b825904b6097412f826704d209cc0b78283050e05d40bc817d051606040c2818b0322065c14e819d054a06940d681b5037a071416281cd009208842c8816908fe126c22e845f050209d413b82f1059a07f40ef82d503d607c4173827d08d611a4298858102ae05740ad45978002002c00480150006003c003801307560ea41d383ad086a10e4219843107460edc1fd83b307e2104c20c801704b2096c12e825f04ce09a4139816f05060a1c0ba817902fa0a2c0c08185031606440cb829d033a0a940d281ad036a06f40e282c5039a0124110821f03fe07e42c8816904f60b8c0f68597092e1114140827505e20b340fe81df03ee079417081e903d60b7c0f382e703c209f4167846b08d2073c29882c70202071c08681bf01ca0acc299842b04d9165e000800b0006003c003801300220eac1d483a7075a10d421b8433086211041d183b707f60ecc1f884130832096412d825d04be099c134827302de0a0c143817502f205f41458181030a062c0c88197053a067415281a5035a06d40de81c5058a07340ea81dd0b2205a413b82d305ae07a40f082df03b2074416481c90b2a124c29980e5023e04340938107022e15bc224843b0ae210f421f826b04de0ab415d81b7035d165600a8003001e0ecc1f884130832005c02482210b2205a4140858505e203f40fe810d05ce040413e846b08d214c22c9c0010006003c0038013000a00441d38343086e10c400b804b04420bcc2c8816706120bec03b80a7018a037404080b3019e03840288087016a036425e83c109760d542858351069e12aa2c7c001000a0d0c011804b045e0bcc2c8816706120bec2c784d1097a029c05980868b2305940b1458f8012000c00780070026001400883a7075a0d0c21b84390862005c0118221045e0f041de83bf0b1e164428c839109a201dc06280dd0102033c0708051016a036425d83550a160d441a784aa8b230004001800f000e004c00283a7075e0d0c21b8431002e008c0258221045e0bcc17a806701be0204070806b00de01dc03e80d3096e133c25d833d079e05840b1823902d610042818351069e12aa2c7c0050686005c0118221045e0e0c1ce84d1018a037406780e1016a03642858351069e12aa2c6c0010016002400a8003001e001c00983a9074e0eb421a8437086610c41d183b707f60fc4209825904b6097412f826704d209cc0b78283050e05d40bc817d051606040c2818b0322065c14e819d054a06940d681b5037a071416281cd0092123c24d845d08be09fc140827504ee0bc416682eb03be07d416a81f103d5) (ReplayFast.packedGroup 5 0x163c1ce84710b32164c1a9816b0472057c1bf84d3041e08042cd827f05d607d42c682df04ee07a422281e504ea077c166459b801200540038013086e10e42cc848f091a09ec2c682768b270004001800f000e004c0028011074e0d0c21b8431002e008c0258221045e0bcc2c8816706120bec2c78383073a16642c9850b09a60d441a7837f095601ac04e80810166014404384bd078212ea2ccc0010006003c0038013000a00441d38343086e10c4011804b045e0bcc2c8816706120bec2c7839d00fa02bc06c808101660384028808701ba134c1bf815f047205ac1a984bd078212ea2c6c0010006003c0038013000a00441d38343086e10c400b80230096088411782f30b22059c18482fb0b1e0e0c1ce858d0b26142c2698351069e0dfc255806b013a02040598051010e12f41e084ba8b1b00040058003001e001c009800500220eac1d483a7075a0d0c21a843308620e8c1db83fb07660fc42098419002e008c12c825b04ba097c133826904e605bc141828702ea05e40be828b030206140c58191032e0a740ce82a5034a06b40da81bd038a0b140e68221045e16440b381690612163c1c1839d077e0d4c0b5823902be05841bf83d309a601dc062820f0102033c100804d00a602d405b81fd03ee0b840f582d503be075c16681cf04ea0b1c21d81c7037e06dc15981af034e0a9c0cf829f03320a5c0c9818d030e0a3c2c684ab04c20d441ee83ed07aa141c29a834b020609b4257810d085612fc0728533065a0fe4132458d800a0d0c00e804b0b22059c17d834f044e0ca425c458f8002002c00480150006003c0038013000a00441d483a7075a0d0c21a8437087210cc21883a3076e0fec1f88413004600a401c825904b6097412f826704d209cc0b78283050e05d40bc817d051606040c2818b0322065c14e819d054a06940d681b5037a071416281cd03aa0774024822f0b22059c0b483090b1e14642c680670132037c13d808101660384035807100e601dc03e80a901a6035c2cc8483093a12342428481050209dc17882d303fa07a40fb82df05c20b9c0f582d503be075c16681cf04ea0b1c24381c7057e06fc0db82b3035e069c153819f053e0a5c2cd84d30b2e16541a98249085a10ac0b5827104da08e4199835702be05841e584df046a135a2cdc3b30832005c02382210b2205a412b838b0b0e09f408c846b08d2049c08e85308b3300040058003001e001c00983a9074e0eb421b8439086610c41d183b707f60ecc1f884130832005c01d804704b2096c12e825f04ce09a4139816f05060a1c0ba817902fa0a2c0c08185031606440cb829d033a0a940d281ad036a)) (q (ReplayFast.packedGroup 3 0x10d421b8439086610c41d183b707f60fc4209802304b2096c12e825f04ce09a4139816f05060a1c0ba817902fa0a2c0c08185031606440cb829d033a0a940d281ad036a06f40e282c5039a08bc2c881670612163c1ce84710b260d4c0b5823902be0dfc269820f0402166c13f82eb03ea07c40f5859904f6117422f827504ee0b3416a81de8b3300040058009002a000c0078007002600141d483a7075a0d0c21a8437086610c41d183b707f60fc4209802304b2096c12e825f04ce09a4139816f05060a1c0ba817902fa0a2c0c08185031606440cb829d033a0a940d281ad036a06f40e282c5039a08bc2c881670612) (ReplayFast.packedGroup 0 0x2002c00480150006003c0038013000a0ea41d383ad0686)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_4 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_4).2 = 0x1000200002000000000008205008000020080000000020500000021010240 := by rfl
theorem last_4 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000200002000000000008205008000020080000000020500000021010240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_4 ok_4
set_option maxRecDepth 65536 in
private def pr_5 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x40048003001e001c009800505f20eb41d78301060610dc21c804b05ea167c0b383090b1a08e40b5834506a601dc05380dd010202cc07080670106036425b836f0a320e0c1ce85088b1b000400480150006003c003800500220be41d583a9075a0ebc18083030766008c0168033006a00dc01c803b0096092c11782f50b3e059c18482fb02be05840b6835507a608dc2c683c1077e0f1c2c883cf0792165405984cf0106023c0488093013201dc06280dd096e020406780e1048e013c02b805f00c201a405f80d101b212cc25a84b106ba090c11e83490b2e11c41c883710a160da419d858f0b360914279824909f5166e01c803b0096092c187859f02ce05a42cd84f5049213ca2c7c003001e001c00983a9075a10e4219802f047e139a2cbc009002a000c007800700260eb421b8439006200ec12584f70a3209042cb8495073a14722c6c0050096167c0b382fb0b1a0f341e5858e8b1b00040058009002a000c00780070026001400882f907560ea41d383ad075e0c041818437087210cc21883a3076e0fec1d983f10826106400b8023006200cc01b80390076012c12c825d04be099c134827302de05c4142817302ee05ec144817f030606240c78221049608bc17a82f7061e167c0b3816906120bec2678077014e0374107808101660384100804f00ae018403380690106021c048809301b207f425b84bd048e0dd427b8519048212541ce858d06260c541e2850706d20d8419d851d049213e412185970b2609f417381f103d6079c0f0859d039e0b1c0e381bf036e06bc2cc859b084209ac15682a5033a0a740cb8295032209940c583ef07f20fa40c28533051a0394130810d07c20f7408185348b3300040058003001e001c00983a9074e10cc21883a3076e0fec1f8804b04b2097412f826704d205bc0b8828502e605dc0bd828902fe060c0c4818f032a0a6c0cd82a3061e107c20e826d04d60acc0d682aa8b2700040058003001e001c00983ab08820fec1d98419002e08842cf816702d211ac234859b0a62107c20e8101021a038c07280ef0a66152c1fa85208b2f000400f804b05ea0c342cf816702d208ac266859707be0c9c19284e88b1b000c007800507560ea41d9804b0b3e059c17d85950b1e0cb4259459f82ca058a2cac0010006003c0038013000a004417c83a7075e0c0421b84310036012c17a859506720d041af82250b3e16341e085910166020c0428099096e12ec2c983c90b3205841b7816302d608e22c6c00505f20c041818023045e16340af8161079a133c2cc80a706ea02cc04384bc8b3f001400883bd061216340b381648b3300040058009002a000c00780070026001400882f907560ea41d383ad075e0c041818437087210cc21883a3076e0fec1d983f10826106400b8023005a00dc01c803b0096096412e825f04ce09a4139816f02e20a140b9817702f60a240bf81830312063c110824b045e0bd417b830f099e01dc05380dd041e020405980e10402015403380690106022c04980d101b207f428c84b7096212541ce851d048e08f41a2850b049213dc1df858d02be05840b2832d07a6059c0b485990b361324235842106d609f413582e703e207ac0f381e10b3a073c16381c7037e06dc0d782ad054a067414e8197052a0644132818b07de0fe40c28533051a0394130810d07c20f7408185348b2b00040058009002a000c00780070026001400882f907560ea41d383ad075e0c041818437087210cc21883a3076e0fec1d983f10826106400b8023005a00dc01c803d0096096412e825f04ce09a4139816f02e20a140b9817702f60a240bf81830312063c110822f05ea0bdc187858f07820ef41df85910166020c04280890116026425b84bb048e0d542c984cf00ee0374107808101c20804029805700d2034406c81fd098612c411483d3047a05940b381690b2a146424a839d0a160da412683610a3a09242cb859b08d6108413e826b05ce07c40f581e703c216740e782c7038e06fc0db81af055a0a940ce829d032e0a540c8826503160fbc1fc83e9030a14cc14680e504c204341f081030a6d16760038013086a10dc0eb82cf03be09d416a844504ed166e1d98419002e00ec110824b0aca04e409f81290a620fac29745998006003c0038013075210e421883e3098d165e00f822b0995165600080090006003c0038013000a0ea418184390862007c02582f507220df428584c906c20f8c263822b0995164e0048003001e001c00983ad086e10e41bf83cf0a3205841b7816302d608e22c8c0090006003c0038013000a0be41d383ad06020c0c21b84390862008c117809f014e12c426884cf068a0e741c8816b0a32037c07080d309760f3c0b0823902c5163e0048003001e001c009800505f20eb41808303086e10e4011822f0b1a057c0b2835502ce0c242c784b10b2202cc05280a7097e13441bf83910712146425e8067010201ca2c8c0090006003c0038013000a0be41d68301060610dc21c8023045e021c04c84bd06ea0e2428c84d106fe01dc25f808100a5163e00080090006003c0038013000a0be41d683af06020c0c21b84390046012c11782f500da027c06880810166038402980670106037425f84b709a20dfc1ca85188b1b001417c83010606058c0b38239061205ac1a28353096212f404f80b3010d) (q (ReplayFast.packedGroup 1 0x10c4011804b045e167c0b3830905f6163411c816b068a0d4c2c884d1099e0e741c8851900ce037c04080e100da01cc06984b1097a0bf41e084ba8b23) (ReplayFast.packedGroup 0 0x90006003c0038013000a004417c83a7075a0c0418184370872)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_5 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_5).2 = 0x1000200002000000000008205008000020080000000020500000021020240 := by rfl
theorem last_5 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000200002000000000008205008000020080000000020500000021020240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_5 ok_5
set_option maxRecDepth 65536 in
private def pr_6 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xbcc2ca816706120bec2c9815f047205ac1a9806701be0204070807301a612f41e084ba8b1f0004001800f000e004c0028011074e0d0c21b843100960bcc2ca816706120bec2c9815f047205ac1a9807d015e02040598051010e12f41e084ba8b230004001800f000e004c0028011074e0d0c21b843100960bcc2ca816706120bec2c9815f047205ac1a9806b013a02040598051010e12f41e084ba8b2700040058009002a000c00780070026001400883ab07520e9c1d68343086610c41d183b707f60e9420483b107660fc420983b508360084011825904ba097c133826904e605bc0b8828502e605dc0bd828902fe060c0c4818f032a0a6c0cd82a3009208bc29280ff021a03942ca81670612164c190859108d6108c21083550b1e1634245839106ea167c269822d0a66124c215842f05020bc40fe85a10b32167413582ab035a166c06780c9019a142c284851b06d20d341bb827d04da09bc17382b303e20aec0f581c903ce0b240f081d903a1166e1d280b5016e166c255459d8002000c007800700260e9c1d68437086600d402582f3061a164c1908591048a10841a8859d068e01f405780c9010202cc0678059011a02f426d84d5065e13622d0c00100160054001800f002600441d183fb074a10241d88413076a106c014852501fe04340788475046a15422cfc00506860e9406280dd019e038405a80b701b2166c28583510955163e000800b00120054001800f000e004c002801107560ea41d383ad068610d421b8439086610c422083a3076e0fec1d2840907620ecc1f88413076a106c00d8023006a00e412c825d04be099c134827302de05c4142817302ee05ec144817f030606240c7822f0a4a03fc08680e301ca03bc2ca8167061216442358245084a108424a839d06fe134c03b80c501ba083c04080cf01c20804026805300d202d405b80c101b207f42cd84ab06a21674285850702d60efc1a58317047212bc0b084bf065a0d7c112851d0a261484124827d0a9614cc173858f07f207c423a826503d609dc14a82d5053a077c0ce82a5034a06b40da81bd038a0b140e681d5059a077413a82d308ba07a416f827a8b1b00040058009002a000c00780070026001400883ab075a0d0c21b843907460fec1d2840907620ecc20983b5083600840118029045e149407f810d01ca03c42ca81670612164428c8067010201ac038807700fa166c255859d02d608e40b0858d09a608b4299842b085e166423a82350aa116360238257071616322cec00506a6165a2cdc00506860074025859502ce0bec194834f044e12e22cbc00506860d441a385028b1b1644114816d046e16342c78599085e165a2c6c029046a16322ccc001001600441fd83a508120ec41da841b001a012c292830d0236049c08881130b22108c21085570aa611242a4459180220e9420483b107660ed420d8525026a04fc094859502ce05a429883eb0a5d165e000800b0006003c003801300220eac22083fb074a10241d883b3076a106c012803b0496149407f8141021a054c07180e501de0534299856907ea109421085210462152a2c7c003001e00441d583a508120ec41d983b5083600ac29280ff021a0394079842b047614cc226855c8b1b000400580150006003c003801300220eac1d483a7075a10d421b843308620e8c1db83fb074a10241d883b307e2104c1da841b0076096412e825f04ce09a4139816f02e20a140b9817702f60a240bf81830312063c0ca829b03360a8c0d181ab036606ec0e182c303960124125852501fe0504086815301ca03c407e814d08ea09dc2a8842b0a6615ac2b48491090611ac140827f0b0a09f417882eb08ba0b9413a81ef059607a416981dc8b270024001800f000e004c0028011075a10dc21c804b0b2a059c18482fb0b2616340af816102da0d541ed82370b1e020403385970b220e741c885188b2f00040058009002a000c00780070026001400883ab075a0ebc1a1843708720e8c1fd83a508120ec41d98413076a106c0118029006200dc01d800d0096092c117852505e60bd418680ff02360504086812702a60394078810f0222044c0a681510b2a059c0b48309088e0dd428c8495073a134405380b30106024c25b824709ee15542ab824108ea08d42a8842b0a6615ac2b283f708d610842c48549090210ec29e458f80020014008834300960bcc2ca816706120bec039858f088e12f22cac16502c5164e00080090006003c0038013000a00441d383ad075e0d0c21b843908620e94011804b045e0bcc17a83c1077a0efc2c9808100d601bc03b807d096e13442678395073a146406f80e101a612ec1aa83cf02c2058c11c816b0802140c1a8834f0955164e0048003001e001c00983a7075a10dc21c843100a2019c25d83550b220e741c885188b2300141a183a5004608bc26880c501ba033c07080b501b2142c1a8834f0955163e000800b002a000c0078013000a00441d7834307460fec1d284090762104c1da841b004600a401b803b008e012c125822f0a4a0bcc17a80ff02360504086812702a603c4089814d00de01dc25b84d1048e095c2b58557085611d411a85508b1b00040048003001e001c0098005075a0d0c21b84390046012c11782f302c6059c11c830902d60d4c25e8073010e02040598067014e13441ce83910a31) (ReplayFast.packedGroup 2 0xd0428283470956089c25c459f8002000c00780070026001400883a7068610dc218804b05e616540b3830905f6164c0af823902d60d4c03880a3010202cc0288087097a0f0425d458d8012000c007800700260eb421b84390b1a0e741c885188b1b0004001800f000e004c0028011074e0d0c21b84310096)) (q (ReplayFast.packedGroup 1 0x57c11c816b06a616442c7858d0b3e165c285834f0955167e003800506860e9400e804b0b2a059c17d859302be08e40b583530b22163c2c6859f06b2) (ReplayFast.packedGroup 0 0xa0d0c1d285950b26)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_6 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_6).2 = 0x1000200002000000000008206008000020080000000020500000021010240 := by rfl
theorem last_6 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000200002000000000008206008000020080000000020500000021010240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_6 ok_6
set_option maxRecDepth 65536 in
private def pr_7 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x190445)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_7 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_7).2 = 0x2000000000000000000000000000000020000 := by rfl
theorem last_7 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_7 ok_7
set_option maxRecDepth 65536 in
private def pr_8 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x1)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_8 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_8).2 = 0x4 := by rfl
theorem last_8 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_8 ok_8
set_option maxRecDepth 65536 in
private def pr_9 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x15)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_9 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_9).2 = 0x400000000000000000000000000000000 := by rfl
theorem last_9 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400000000000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_9 ok_9
set_option maxRecDepth 65536 in
private def pr_10 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x1)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_10 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_10).2 = 0x4 := by rfl
theorem last_10 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_10 ok_10
set_option maxRecDepth 65536 in
private def pr_11 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x9bc1638323039e12dc0eb820303be080416a81fd03d607dc17045ad802a000c00783ad07e2104c13985b302ce05a42c285a301fa07dc08682e1020207ac2ca82d50842077c2d481d7035e073c0db82c7038e06fa2d2c0150006003c1d683f10826005c0258273044216cc0b381690b4a129c2c285a301fa07dc08682e101fe040408181eb0b2a0b5421081df03ae073c16381c7037e06dc0d785ad05ee16a41f684590a7116b6001800f000e004c1d483a7086610c41d183b707f60fc4025825904ba097c133826902de16cc0b381690b5a16ac188825b04d60a0c1568287054a05d40ce8179053a05f40cb828b032206040c581848b4b0054001800f000e004c00883a9074e0eb4219843107460edc1fd83f10826115422d804b04b2097412f826704d209cc0b785b302ce05a42d2858501fa043407f8101021216542bc842108b2168c0fb82e103d60b540ef81d7039e0b1c0e381bf036e06bc2d485ad0b560c4412d826b05060ab414382a502ea06740bc829d02fa065c14581910302062c0c245a98006003c003801307520e9c219843107460edc1fd83f10096096412e825f04ce09a40b78171050a05cc0bb817b05120bdc187826104d60a341568185054a062c0ce8191053a065a2d1c009002a012410f81fd05da0bc413f847105011696001800f000e004c1d483a7075a10cc21883a3076e0fec1f88413006a012c12c825d04be099c134827302de05c4142817302ee05ec1448049043e07fc2d9816702d2124c2da846b048a109421085a7054e067c14f8199032606340c385a505ee0c3c2d1826104d60a340c2818b0322065c14e819d054a0ab40d781b7037e071c16082c704e2073c0eb81df05aa07ac17081f705d207f4176827d040209fc1c9837906da086c28a45a58006003c003801307520e9c1d6843308620e8c1db83fb07e2104c025825904ba097c133826904e605bc024821f03fe16cc0b485a50b52096c188828304d60a1c0ba817902fa0a2c0c08185031606440cb829d033a0a9415681af036e06fc0e382c1058e09c40e781d703be0b540f582e103ee0ba40fe82ed04fa080413f839306ca0db410d85128b6b106422a803b049616cc0b381690ad2165409c813f025116ce0b281628b4f00d42358245084a10842d345a1800e004c21c8049043e07fc0fc827b0b420b8c0f645b1802a004c008845508b611dc23a857b0006003c00883ab075e0fec1d9841908aa116c0108023006e0034025822f05e60bd41868109024a04ec0868127027e039408881130252165421184210a921564123842f096e14cc041822d0166029c26745a1800e004c21b82770b420b5c0f045af801200540038013002211041db83fb0906128c245848f091a12042cc856f021a03da2d6c0150006003c003801308660fec1f88413006a099c13485850b5a03f40c3810d031a04040c98595033211ac122842508420a7c2d382a7033d163600281630472059c0b583090b1916b600a8003001e001c00983a9074e10c41d183b707e2104c00b825904ba097c0b782210b52161407e810d01fe040c2d5825b05060a1c0ba817902fa0a2c147826107da116429c45ab8022106422a80170442102429345a98006003c003801307520e9c21883a3076e096412e825f02de129c24985a30b4a098412d828f05060a2c143817d02f205d22d3c003001e0eb420982730092087c0ff81a7055e06bc13581b7037e071c16082c704e2073c0eb81df05aa07ac17081f705d207f4176827d040209fc1b3836d04360e4c28945a5802a000c007801107560ecc20c845508b6005c11084090762149c07f8155021a057407281590a6612642bd45a38022115422d801704420fb422c85790a7204ec09f812a8b430054001800f000e004c00883a9074e0eb421a8433086211041d183b707f60fc4209841908aa005c12c825d04be099c134827302de088413a856f059e03dc08b8131039e0434093813f058e03fc0818109023e04f40e38585037e129c24981b7035e069c153819f053e06640c9818d030e167c130828f051605f40bc8175050e0a0c12d8409089e149a2cfc0150006003c00883ab0766106422a845b002e08841f0845107da15ec29a8499077214ca2cec009002a001c0098435086e012424d845d08be0a0413a827705e20b3417581df03ea0b540f881ea8b37001c00984370872079416a81e904ee0b7c22f827a8b3300441d9841908b6005c11081010216161c23184650a59165e001800f000e004c00883a9074e10c41d183b70832115422d80170076096412e825f02de088412584870b0e0464093811b024604942b58579082a1164294826104b60a3c141828b050e05f40bc81748b2b0ecc20c8017044214c41f5852e8b27002400a8007002610e417382e505be0bac13d848f04fd164600a8003001e0ecc1f884130832115400b803b0442092c29881010252043409f80fd0272161424985688b1f001c00984370872079c16b81eb04ee0b8422f827a8b1b0024001800f000e004c00283ad075e10dc21c8023009608bc17982f50b1a02cc05384d1099e0e6c2c784b700de036c04080e100ce035428c83970979163e0048003001e001c0098005075a10dc21c804b05e6101c1ca84bd0a3201cc04080668b1b000c0078005075e012c17982f50106021c25b84070979) (ReplayFast.packedGroup 6 0x57c178830705020e7c26845ad8006003c003801307520e9c1d68435086610c41d183b707f60fc4209804b04b2097412f826704d209cc0b78171050a05cc0bb817b051205fc0c18189031e065414d819b054616cc0b385a504ea0c4413582ab035a06d40de82b9038a0afc13782c504e2073416681df0b3607d417385b104fa086c1b6836b06ca14422ccc003001e001c009801107520e9c1d68435086610c41d183b707f60fc4209841908aa005c01a825904ba097c133826904e605bc0b8828502e605dc0bd8289044216cc0b381690b4a09d4146828f030a0a2c0c5817d032205e40cb8175053a0a1c0ce8283054a096c0d282ad089e0ec429481ad026a06d409f81bd057204a40e282bf0b2a0b142358245084a108c21081cd04e209bc13582cd03be166c0fa82e70b6209f410d836d06d60d9c288459d8006003c0038013000a0ea41d383ad075e10d4219843107460edc1fd83f10826106422a8023006e00ec023804b04b2097412f826704d209cc0b78171050a05cc0bb817b0512092c11782f305ea16cc0b381690612169413a830106060bdc187859d08421654094814b027e054c09c81430b2609841468185031606440cb829d033a0a940d281ad036a06f40e282c5039a0b340ef859b03ea16c4101820f096e134412382570acd16c610085b08b3707c40f5859a8b27004422885928b63002400a85b302ce05a42d285af03f60bac177827f08e20a022c9c011002e08842d9816907c20fb422b85388b3b000c00780070026001400883a9074e0eb41d78435086610c422083a3076e0fec1f884130832115400b801b004600dc01d803d008e012c12c825d04be099c134827302de05c4142817302ee05ec144817f030606240c781950536066c1518221049608bc17982f50b66059c0b483090b4a09d42d4826b07c211441f682ab055a06b415281b5056606740de82b9053a071415f8197052a0b140c881cd05220b340ef81e503d207bc2ce82570942134403b80a7018a083c04080b3019e080403180670106030425b82470b261654094814b027e054c09c81430aca14e429a842d085609341ea822507ce09c4136826304ca0ccc19f835d09fd164e0048003001e001c00983ad086e10e401a85b302ce0914212842304e209bc1b885930a3209f41c2836b0a29167600a8003001e001c009800500220ebc21b845508b6005c01a803d0096088417982f50b66059c0b483090b4a16740f582d50b3609dc17384770af604ec09f81290256165429c853508d609142128423049a0ee413e827104de16c41b6836b0646144425b80b10166020a2cec0070026004421c844108aa116c00b803f044216cc0b3816903e20b840fa82e704f607ec22f859d0b2a16d40808129029610ac086813f02a603e409d81430af614d412783d50aed167600480150006003c00283af00960bcc17a85b302ce05a418485a50b5e11ac211827d04de167413f847106e20a0425b820305dd16760028023045e16cc0b383090b3a0bac1cf8201041e13422d2c009002a000c00780070026001400883a7075a0ebc21b8439086610c422083fb07e2104c20c845508b6006c01a8039007600f401f804b04ce09a4139804904960bcc17a821f03fe07e42d9816702d20c2417d844508ba10ec13b827b05c607b416b81e103b2074416481c9038206e40d881a90552068415085a50906128c245849d090216642438587021a04640a780e901e203e40938153023a048c09281470b2a15ac122842508461084124842b082a105c2d685a70af615e4127824d088611642bb855b0ab20f0c11b816d045214fc11283e90b6e064c0c681870b2e0c0418185a90b1a06bc25d81b700a20aec040826f00de0c8c25b45978006003c0038013000a0eac1d483a7075a10dc219843107460edc1fd83f10826012c12c825d04be099c134827302de05c4142817302ee05ec144817f030606240c781950536066c15182f30b66059c0b4830905f6165c18283110b5609ac03880a3040a0aac04080b3040206b4026805100b6021c0fe84ad097607dc25e82e1080610140f584e305aa09b40ef82b303ae06fc0e782c7038d16de001800f000e004c219844107f60fc4025826704d20c340cc8299053e09940cf82a7034e0abc0d7826b036e0ad40df826d05820cbc18c827109aa0d7403c84ff0102018a2d5c005009616cc0b382fb060a12e22d3c00700260014008844108aa116c01f83d708a6156c221857d049e15da2d6c003001e0e8c1fd8413005208d42a845a5802a000c0078007002600441d483a7086610c41d183b707f60fc4209841908aa00ec12c825d04be099c134816f049616cc0b381690b4a114c228844f02c208e40b585ad04b60a0c143817502f205f41458181030a062c0c88197053a067415285a70b2a0404094810d027e03f409c8585094e124c2b445a78006003c0038013000a0eb421983fb07e2104c025826704d209cc024821f03fe16cc0b3830908d6108c21085a7054e067c14f8199032606340c3828f04c20c4413582ad035e06dc0df82bb038e09bc1638323039e075c0ef82d503d60b840fb82e903fa0bb413e820104fe0dac10e83730726146a2d6c003001e00141d683af0826012c13982f305ea16cc0b38309060216b425384930b6a108c21085a9035e06dc0df82bb038e)) (q (ReplayFast.packedGroup 5 0x15bc21082e301ee07b408682d701fe078416781cf058e071c0df81b7035e16cc18882f704d6169c156825b054a0a0c0ce8287053a05d40cb8179032205f40c5828b030a06022d9c009002a000c007800700260eb421a8437087211041db83fb082609cc024821f03fe07e42d9816702d2169413a85af0b46129c249849b092e16d413d82770ade108417180f7022e07b4086812705ae040c084811f03c20b3c0e782c7038e06fc0db81af0b42167c2d445a38006003c003801307520e9c1d68435086610c41d183b707f60fc4209825904ba097c133826904e605bc2d9816702d2169413a85af0b4607dc0f981ed0b1e078416781cf058e071c0df81b7035e069c153819f053e06640c9818d030e16742cc85ad0b2a0404094814b02ae043409f815302ba038c07280eb01da03ec09a813b0286056c2d3825b05060a1c0ba817902fa0a2c0c0818503160a4c0c88197052e0a740ce82a5034a0ab40d681b5037a071416281cd059a077c2cd81f505ce16c410285b70b22165c2c982608b2f001400e8305044e165a2c8c0150026004422a845b008a16cc0b381690b4a16bc12a84a108d211b42c1857d08fa11dc2c84597802a001c009800508820ecc00b801b009608842d9816702d20bec13e836509720ca4195835f044a098c13283d307de0fe429085430a8a104423c857e8b6f012c2db831104d5169e008841908aa005c110844f076214a22dbc003001e001c009801107560ea41d383ad086a10cc218844107460edc1fd83b307e2104c20c80170036008c01e825904ba097c133826904e605bc110822f0b6605a42d2827504c20f8422883ed0b6e14d429c825b07aa08941dc83e7049a0a0c143817502f205f41458181030a062c149819104c6065c14b829d04ca067418582a50a8e06941568533035a09ac216842b036a0acc13681bd065e0cfc0e282bf058a09c40e6835d059a13fc0ef82190b3616c40fa45ad8006003c003801300220ea41d383ad086a10cc21883a3076e0fec1f88413006a096412e825f04ce09a4139816f0b6605a42d2827508d609142128423084216b413083e108a20fb42db825b05060a1c0ba817902fa0a2c0c08185031606440cb829d033a0a940d281ad036a06f415c81c504de0b140e682cd03be166c0fa82e70b6209f410782150b4d16de00a8003001e004c002801107460edc1d983f10832115422d8017044216cc0b3816908120ec429480ff023604d40868127027e039c0878129025614b429a83f307aa14f423983c10a75169e00180050046012c024822f05ea0c342d9816702d20c242d285af06d613b4190832306e205ac13f823905d6) (q (ReplayFast.packedGroup 1 0x10dc21c8433086211041d183b707f60fc4209804b04b2097412f826704d209cc0b78049043e07fc0fc85a504ea168c25384930936125c2da827b04ee) (ReplayFast.packedGroup 0 0x9002a000c007800700260ea41d383ad086a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_11 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_11).2 = 0x2000200002000000000008204008800010080000000020500000021000248 := by rfl
theorem last_11 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000200002000000000008204008800010080000000020500000021000248 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_11 ok_11
set_option maxRecDepth 65536 in
private def pr_12 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x4104a1)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_12 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_12).2 = 0x2000000000000000000000000000000020000000000000000000000000000 := by rfl
theorem last_12 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_12 ok_12
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
private theorem unit_pin {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have b79 : plus l z d 79 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 79 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j12.mpr trivial)
  have b14 : plus l z d 14 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j13.mpr trivial)
  have b1 : plus l z d 1 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 0 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit_pin (f:=total l z d) (x:=slot 0 0) (portPin (p:=z) (d:=d) (t:=l) hp 0 0 ins (by decide))
  have b65 : plus l z d 65 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 0 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit_pin (f:=total l z d) (x:=slot 0 1) (portPin (p:=z) (d:=d) (t:=l) hp 0 1 ins (by decide))
  by_cases h_120 : (∃ i,(z i).2.val=55 ∧ (z i).1≠(z 0).1)
  ·
    have b120 : plus l z d 120 = true := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 120 = true ↔ (∃ i,(z i).2.val=55 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 55 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact eq.mpr (h_120)
    by_cases h_56 : (∃ i,(z i).2.val=55 ∧ (z i).1=(z 0).1)
    ·
      have b56 : plus l z d 56 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 56 = true ↔ (∃ i,(z i).2.val=55 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 55 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_56)
      exact peel_all [113,241] _ (Reuse27.last_12 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b56,b120]) rfl
    ·
      have b56 : plus l z d 56 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 56 = true ↔ (∃ i,(z i).2.val=55 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 55 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_56) (eq.mp a))
      by_cases h_65 : (∃ i,(z i).2.val=0 ∧ (z i).1≠(z 0).1)
      ·
        have b65 : plus l z d 65 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 65 = true ↔ (∃ i,(z i).2.val=0 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 0 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_65)
        by_cases h_1 : (∃ i,(z i).2.val=0 ∧ (z i).1=(z 0).1)
        ·
          have b1 : plus l z d 1 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 1 = true ↔ (∃ i,(z i).2.val=0 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 0 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_1)
          exact peel_all [3,6,9,24,29,56,58,65,103,112,131,135,146,153,159,205,225,241] _ (Reuse27.last_11 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b3,b4,b12,b14,b28,b29,b32,b51,b56,b65,b67,b73,b76,b79,b102,b112,b120]) rfl
        ·
          have b1 : plus l z d 1 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 1 = true ↔ (∃ i,(z i).2.val=0 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 0 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_1) (eq.mp a))
          exact peel_all [2] _ (Reuse27.last_10 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl <;> simp [b1]) rfl
      ·
        have b65 : plus l z d 65 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 65 = true ↔ (∃ i,(z i).2.val=0 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 0 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_65) (eq.mp a))
        by_cases h_1 : (∃ i,(z i).2.val=0 ∧ (z i).1=(z 0).1)
        ·
          have b1 : plus l z d 1 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 1 = true ↔ (∃ i,(z i).2.val=0 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 0 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_1)
          exact peel_all [130] _ (Reuse27.last_9 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl <;> simp [b65]) rfl
        ·
          have b1 : plus l z d 1 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 1 = true ↔ (∃ i,(z i).2.val=0 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 0 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_1) (eq.mp a))
          exact peel_all [2] _ (Reuse27.last_8 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl <;> simp [b1]) rfl
  ·
    have b120 : plus l z d 120 = false := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 120 = true ↔ (∃ i,(z i).2.val=55 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 55 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact Bool.eq_false_iff.mpr (fun a => (h_120) (eq.mp a))
    by_cases h_56 : (∃ i,(z i).2.val=55 ∧ (z i).1=(z 0).1)
    ·
      have b56 : plus l z d 56 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 56 = true ↔ (∃ i,(z i).2.val=55 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 55 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_56)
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
          exact peel_all [17,145] _ (Reuse27.last_7 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b8,b72]) rfl
        ·
          have b8 : plus l z d 8 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 7 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
          exact peel_all [6,9,16,24,29,56,58,65,103,113,135,145,146,153,159,205,225,240] _ (Reuse27.last_6 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b8,b12,b14,b28,b29,b32,b51,b56,b67,b72,b73,b76,b79,b102,b112,b120]) rfl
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
          exact peel_all [6,9,17,24,29,56,58,65,103,113,135,144,146,153,159,205,225,240] _ (Reuse27.last_5 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b8,b12,b14,b28,b29,b32,b51,b56,b67,b72,b73,b76,b79,b102,b112,b120]) rfl
        ·
          have b8 : plus l z d 8 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 7 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
          exact peel_all [6,9,16,24,29,56,58,65,103,113,135,144,146,153,159,205,225,240] _ (Reuse27.last_4 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b8,b12,b14,b28,b29,b32,b51,b56,b67,b72,b73,b76,b79,b102,b112,b120]) rfl
    ·
      have b56 : plus l z d 56 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 56 = true ↔ (∃ i,(z i).2.val=55 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 55 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_56) (eq.mp a))
      by_cases h_87 : (∃ i,(z i).2.val=22 ∧ (z i).1≠(z 0).1)
      ·
        have b87 : plus l z d 87 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 87 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 22 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_87)
        by_cases h_23 : (∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1)
        ·
          have b23 : plus l z d 23 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 23 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 22 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_23)
          exact peel_all [6,9,24,29,47,56,58,65,103,112,135,146,153,159,175,205,225,240] _ (Reuse27.last_3 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b12,b14,b23,b28,b29,b32,b51,b56,b67,b73,b76,b79,b87,b102,b112,b120]) rfl
        ·
          have b23 : plus l z d 23 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 23 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 22 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_23) (eq.mp a))
          exact peel_all [9,24,29,46,56,58,65,103,112,135,146,153,159,175,205,225,240] _ (Reuse27.last_2 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b12,b14,b23,b28,b29,b32,b51,b56,b67,b73,b76,b79,b87,b102,b112,b120]) rfl
      ·
        have b87 : plus l z d 87 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 87 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 22 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_87) (eq.mp a))
        by_cases h_23 : (∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1)
        ·
          have b23 : plus l z d 23 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 23 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 22 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_23)
          exact peel_all [6,9,24,29,47,56,58,65,103,112,135,146,153,159,174,205,225,240] _ (Reuse27.last_1 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b12,b14,b23,b28,b29,b32,b51,b56,b67,b73,b76,b79,b87,b102,b112,b120]) rfl
        ·
          have b23 : plus l z d 23 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 23 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 22 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_23) (eq.mp a))
          exact peel_all [9,24,29,46,56,58,65,103,112,135,146,153,159,174,205,225,240] _ (Reuse27.last_0 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b12,b14,b23,b28,b29,b32,b51,b56,b67,b73,b76,b79,b87,b102,b112,b120]) rfl
