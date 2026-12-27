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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4588025))) (.fork (.fork (leaf 46734412128261) (leaf 4440547)) (.fork (leaf 4489617) (leaf 101716973625397)))) (.fork (.fork (leaf 39729766433) (.fork (leaf 37934023614467) (leaf 66526426882121))) (.fork (.fork (leaf 4407807) (leaf 70926889590849)) (.fork (leaf 16084282273381965851) (leaf 128108474212521))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56007327) (.fork (leaf 44562194537) (leaf 68723570810925))) (.fork (.fork (leaf 123710025212121) (leaf 57842559)) (.fork (leaf 62129454243881) (leaf 713101823203087120943374598160)))) (.fork (.fork (leaf 68727329300533) (.fork (leaf 1228109365533442170262822191216) (leaf 4522399))) (.fork (.fork (leaf 470490374939) (leaf 97318524526761)) (.fork (leaf 107211444477955) (leaf 1129071441495734758279360872520))))) :=
  ⟨⟨⟨(monoC true 18 8 (by decide)),⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(monoC true 28 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139104396091565) (.fork (leaf 140200551768223) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 54516201)) (.fork (leaf 72018749857795) (leaf 138005018271867)))) (.fork (.fork (leaf 130303738617901) (.fork (leaf 125908377247941) (leaf 65427854876711))) (.fork (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676)) (.fork (leaf 41206341687) (leaf 114912724033677))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(monoC true 10 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 105014166282395) (.fork (leaf 57236277) (leaf 87421576536091))) (.fork (.fork (leaf 59930162339885) (leaf 141303956250857)) (.fork (leaf 1010224360840220446634527490072) (leaf 56318661)))) (.fork (.fork (leaf 103915996946589) (.fork (leaf 689) (leaf 62127843434513))) (.fork (.fork (leaf 475457037097) (leaf 4588029)) (.fork (leaf 96211495673895) (leaf 54225993848))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),⟨(monoC true 25 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(monoC true 20 5 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (missingC h 59 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55794309) (.fork (leaf 4407735) (leaf 43219853397))) (.fork (.fork (leaf 440421933773) (leaf 66528440279127)) (.fork (leaf 138005018599635) (leaf 38118957065)))) (.fork (.fork (leaf 34636831121435) (.fork (leaf 4538825) (leaf 120409073868827))) (.fork (.fork (leaf 56728311) (leaf 4399639)) (.fork (leaf 125909316427875) (leaf 54860307))))) :=
  ⟨⟨⟨(monoC true 17 6 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 41 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (bothC h 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 22 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 95119231787051) (.fork (leaf 1247920940039696207939779362936) (leaf 58384713))) (.fork (.fork (leaf 4440491) (leaf 139105066770555)) (.fork (leaf 4407763) (leaf 4391291)))) (.fork (.fork (leaf 452503003883) (.fork (leaf 99516876496949) (leaf 601))) (.fork (.fork (leaf 109412615250051) (leaf 911196409186092210184163819568)) (.fork (leaf 467537224469) (leaf 70926621089857))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 35 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 14 28 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 673) (.fork (leaf 69823350956079) (leaf 141302345490649))) (.fork (.fork (leaf 44535523155985) (leaf 4506029)) (.fork (leaf 96211495673899) (leaf 69827243663423)))) (.fork (.fork (leaf 113812943986823) (.fork (leaf 455724622579) (leaf 1084509830362490931464203583542))) (.fork (.fork (leaf 42817151055) (leaf 123710025097375)) (.fork (leaf 4506097) (leaf 470893077275))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132503030833321) (.fork (leaf 67626072629275) (leaf 136903762026649))) (.fork (.fork (leaf 107213323526147) (leaf 102815008776219)) (.fork (leaf 28039358603267) (leaf 4227393)))) (.fork (.fork (leaf 4563499) (.fork (leaf 54696447) (leaf 132505178579145))) (.fork (.fork (leaf 58384681) (leaf 97318390046765)) (.fork (leaf 4489723) (leaf 4374829))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 51809779796) (leaf 56630687899719))) (.fork (.fork (leaf 4588005) (leaf 55450203)) (.fork (leaf 42145980485) (leaf 110511187370119)))) (.fork (.fork (leaf 114912723574861) (.fork (leaf 57285435) (leaf 4407727))) (.fork (.fork (leaf 62125695672337) (leaf 4325659)) (.fork (leaf 4456857) (leaf 56367819))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩,⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(monoC true 20 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124801751244899) (.fork (leaf 62127843418129) (leaf 1242968575382764907675556429942))) (.fork (.fork (leaf 100616656707719) (leaf 476933612333)) (.fork (leaf 48934106603593) (leaf 140204578889951)))) (.fork (.fork (leaf 96214717030447) (.fork (leaf 70927023808577) (leaf 128108608430249))) (.fork (.fork (leaf 43756789853) (leaf 94018647187587)) (.fork (leaf 53926305) (leaf 139104664330421))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(incC true 30 61 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 48453926946) (.fork (leaf 55530505183301) (leaf 129207851573347))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 450892194535)) (.fork (leaf 4374827) (leaf 4424185)))) (.fork (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 58384741) (leaf 4571561))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 139105067229307)) (.fork (leaf 1153833264669805403740172337234) (leaf 49796268086))))) :=
  ⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 13 26 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506083) (.fork (leaf 4538769) (leaf 134702591025205))) (.fork (.fork (leaf 40132468775) (leaf 112706183635021)) (.fork (leaf 4407791) (leaf 1020129090227928585098253926428)))) (.fork (.fork (leaf 57056031) (.fork (leaf 70926889525313) (leaf 15940131898786537499))) (.fork (.fork (leaf 136905372803241) (leaf 136901614280873)) (.fork (leaf 44964896879) (leaf 44535523156041))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 24 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440533) (.fork (leaf 66527500754985) (leaf 135805190037703))) (.fork (.fork (leaf 118208171532423) (leaf 55614063)) (.fork (leaf 140202833862871) (leaf 53565813)))) (.fork (.fork (leaf 4227361) (.fork (leaf 88521357598865) (leaf 57465681))) (.fork (.fork (leaf 132503030849709) (leaf 67626206978075)) (.fork (leaf 123709622493337) (leaf 1129066605497276867736515969096))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(monoC true 16 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(monoC true 5 2 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(monoC true 26 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16480603444543774819) (.fork (leaf 130307497500845) (leaf 56548065))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 54663675)) (.fork (leaf 732911281978543932467369525284) (leaf 4276601)))) (.fork (.fork (leaf 72022507954179) (.fork (leaf 130303739125805) (leaf 1252872095844639916863203786938))) (.fork (.fork (leaf 4292909) (leaf 51407077454)) (.fork (leaf 4473317) (leaf 623))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(monoC true 21 8 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(monoC true 11 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 38 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 92918464454791) (.fork (leaf 121510062301325) (leaf 105014032031895))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 141304224751841)) (.fork (leaf 62125695672361) (leaf 123709622509781)))) (.fork (.fork (leaf 4210971) (.fork (leaf 1010214688548219814063071363096) (leaf 42686259806))) (.fork (.fork (leaf 70927023349823) (leaf 113811198697607)) (.fork (leaf 444985893593) (leaf 4489679))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 44535388905489) (.fork (leaf 100617059377319) (leaf 58203051))) (.fork (.fork (leaf 141304358985951) (leaf 457201197817)) (.fork (leaf 4522423) (leaf 55528894341157)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 57662313) (leaf 4530727))) (.fork (.fork (leaf 140203907735727) (leaf 464852542219)) (.fork (leaf 48051224604) (leaf 990414902064898750246514917392))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(monoC true 30 10 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(incC true 17 35 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),⟨(monoC true 27 10 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4292907) (.fork (leaf 137997233119323) (leaf 1247920940039705221736103870584))) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 58384725)) (.fork (leaf 140204578660475) (leaf 70926889607261)))) (.fork (.fork (leaf 117111747322053) (.fork (leaf 50601672770) (leaf 99516339658901))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 4972718)) (.fork (leaf 911196409186092210184164016208) (leaf 57105189))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 41 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (dblC h 22 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(monoC true 24 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304358969569) (.fork (leaf 35737416622125) (leaf 68727060930605))) (.fork (.fork (leaf 15940171481205268579) (leaf 56187573)) (.fork (leaf 45636067449) (leaf 443643552467)))) (.fork (.fork (leaf 44535523123217) (.fork (leaf 58022805) (leaf 4489725))) (.fork (.fork (leaf 96214716899371) (leaf 127007083520135)) (.fork (leaf 53823291506) (leaf 641))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(monoC true 19 8 (by decide))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(incC true 8 16 5 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 128106594902153) (.fork (leaf 69827109511271) (leaf 4588017))) (.fork (.fork (leaf 57613155) (leaf 22541129293829)) (.fork (leaf 132503030833297) (leaf 136904298930329)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4456905) (leaf 16228415060087103611))) (.fork (.fork (leaf 464449839883) (leaf 4325697)) (.fork (leaf 129207986053219) (leaf 448207512287))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(incC true 11 22 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123709085556881) (.fork (leaf 137997098901619) (leaf 4588027))) (.fork (.fork (leaf 70927023825015) (leaf 52212482138)) (.fork (leaf 437334549187) (leaf 121509793800269)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 1228113899115946189564484649072) (leaf 4407711))) (.fork (.fork (leaf 123709622509721) (leaf 76425118900227)) (.fork (leaf 69826572574823) (leaf 16516663028424859803))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (missingC h 44 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4538777) (.fork (leaf 105015642808479) (leaf 124801482776611))) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 62127843385361)) (.fork (leaf 100617059360903) (leaf 58399683)))) (.fork (.fork (leaf 11545476112387) (.fork (leaf 140204578824383) (leaf 132506789388457))) (.fork (.fork (leaf 136901614297269) (leaf 112711552868493)) (.fork (leaf 53959077) (leaf 56628540153895))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(monoC true 31 11 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 473577759523) (.fork (leaf 99517816021045) (leaf 56908557))) (.fork (.fork (leaf 48856629288) (leaf 55073325)) (.fork (leaf 935920755438411884356153589818) (leaf 4497955)))) (.fork (.fork (leaf 4424105) (.fork (leaf 58384761) (leaf 4555177))) (.fork (.fork (leaf 140204713140347) (leaf 55530505150469)) (.fork (leaf 4506001) (leaf 57729259741193))))) :=
  ⟨⟨⟨(incC true 28 56 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩⟩,⟨⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(monoC true 13 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 101716973494325) (.fork (leaf 593) (leaf 4276533))) (.fork (.fork (leaf 138003407855771) (leaf 1223161534459014884902752075886)) (.fork (leaf 105015105871919) (leaf 4432411)))) (.fork (.fork (leaf 16079778123998781467) (.fork (leaf 136905372803273) (leaf 101716973658265))) (.fork (.fork (leaf 665) (leaf 35738356211759)) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66527500755017) (.fork (leaf 52883652708) (leaf 100615985488007))) (.fork (.fork (leaf 455456154355) (leaf 123710025162959)) (.fork (leaf 68727329169461) (leaf 1228113899115955198964373258352)))) (.fork (.fork (leaf 57449295) (.fork (leaf 69826572574767) (leaf 132507057627309))) (.fork (.fork (leaf 56531679) (leaf 792339658304644129070137081888)) (.fork (leaf 4424161) (leaf 54532587))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 26 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(monoC true 10 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 72019286728707) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 55401045) (leaf 615)) (.fork (leaf 4571527) (leaf 114912724033613)))) (.fork (.fork (leaf 4309361) (.fork (leaf 122606352326811) (leaf 1064700371365736244199323451438))) (.fork (.fork (leaf 35737416605737) (leaf 68726792233005)) (.fork (leaf 16516627844052246619) (leaf 139100905971885))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124801482793059) (.fork (leaf 5014110) (leaf 96217938911367))) (.fork (.fork (leaf 54303183) (leaf 4407759)) (.fork (leaf 99517413531813) (leaf 58186665)))) (.fork (.fork (leaf 141304358985975) (.fork (leaf 54494462076) (leaf 457066963705))) (.fork (.fork (leaf 645) (leaf 29140078370853)) (.fork (leaf 66528440279095) (leaf 138005018599603))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(monoC true 30 9 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(incC true 17 35 6 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57645927) (.fork (leaf 40134925950981) (leaf 68725718556749))) (.fork (.fork (leaf 569) (leaf 4587977)) (.fork (leaf 132507192058031) (leaf 464718308107)))) (.fork (.fork (leaf 46732801122309) (.fork (leaf 129208120270947) (leaf 54876693))) (.fork (.fork (leaf 4210987) (leaf 132505178546321)) (.fork (leaf 137997233119347) (leaf 1247920940039705215139034103928))))) :=
  ⟨⟨⟨(monoC true 27 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(incC true 22 44 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(monoC true 12 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384717) (.fork (leaf 140204578857083) (leaf 44535388905541))) (.fork (.fork (leaf 134705812644067) (leaf 55253571)) (.fork (leaf 139103322218701) (leaf 965653078595662189055595044870)))) (.fork (.fork (leaf 911196408632676376074215096368) (.fork (leaf 57088803) (leaf 66526426865737))) (.fork (.fork (leaf 67627146567723) (leaf 56171187)) (.fork (leaf 45501833335) (leaf 87420906365063))))) :=
  ⟨⟨⟨(endC h 37 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel)),(monoC true 19 7 (by decide))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 443509318355) (.fork (leaf 58006419) (leaf 4440573))) (.fork (.fork (leaf 4587989) (leaf 1084509830362490931464203714614)) (.fork (leaf 639) (leaf 140202833862815)))) (.fork (.fork (leaf 4530727) (.fork (leaf 123705863954577) (leaf 136904298930377))) (.fork (.fork (leaf 16480616639220310139) (leaf 120407194820635)) (.fork (leaf 46843117578) (leaf 4260161))))) :=
  ⟨⟨⟨(incC true 8 16 4 (by decide +kernel)),⟨(monoC true 29 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4588001) (.fork (leaf 448073278175) (leaf 114912724066449))) (.fork (.fork (leaf 58384685) (leaf 130304007577645)) (.fork (leaf 1158785629363639204299945443412) (leaf 51944013910)))) (.fork (.fork (leaf 131407277777123) (.fork (leaf 87421443301511) (leaf 629))) (.fork (.fork (leaf 110512261111943) (leaf 822024830477183337389646970892)) (.fork (leaf 4342043) (leaf 16228362279233740827))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),⟨(incC true 11 22 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138004616012003) (.fork (leaf 4473241) (leaf 461765157637))) (.fork (.fork (leaf 124802288115811) (leaf 1188499817268446144018875940960)) (.fork (leaf 445254361817) (leaf 114912858317001)))) (.fork (.fork (leaf 931005867666333555936184696888) (.fork (leaf 4407799) (leaf 58383297))) (.fork (.fork (leaf 66526426882133) (leaf 136905372803301)) (.fork (leaf 55958169) (leaf 101717107974313))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(incC true 20 41 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(monoC true 31 10 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 653) (.fork (leaf 53942691) (leaf 56628003282983))) (.fork (.fork (leaf 134705544077493) (leaf 99513654485013)) (.fork (leaf 4596271) (leaf 56892171)))) (.fork (.fork (.fork (leaf 42336097181701) (leaf 129207851311203)) (.fork (leaf 990414901474535384244131266576) (leaf 55056939))) (.fork (.fork (leaf 137996964552795) (leaf 4456953)) (.fork (leaf 1049843277800734667185996464168) (leaf 58384743))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(monoC true 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel)),(endC h 50 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 841863303177095435342177665044) (leaf 139105067163771))) (.fork (.fork (leaf 95115071070253) (leaf 4596271)) (.fork (leaf 4571537) (leaf 452368769771)))) (.fork (.fork (leaf 103915996749877) (.fork (leaf 599) (leaf 123709890928845))) (.fork (.fork (leaf 112713566560333) (leaf 911196409186092209084383756336)) (.fork (leaf 85218258313243) (leaf 67627280851043))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),(incC true 14 28 4 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 15935627749403353115) (.fork (leaf 132506789159081) (leaf 56138415))) (.fork (.fork (leaf 136901614280857) (leaf 671)) (.fork (leaf 69823350956087) (leaf 473980461859)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4473301) (leaf 57731273269289))) (.fork (.fork (leaf 118209782210711) (leaf 455590388467)) (.fork (leaf 1084509830362490931463398277174) (leaf 5218380))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel)),(monoC true 19 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123710025162911) (.fork (leaf 53582199) (leaf 4260129))) (.fork (.fork (leaf 4456945) (leaf 470758843163)) (.fork (leaf 67626341195803) (leaf 136903762026697)))) (.fork (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 16476099295160590435) (leaf 139104127393965))) (.fork (.fork (leaf 463241732871) (leaf 125909315919971)) (.fork (leaf 792339655980340863884071403552) (leaf 4522465))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel)),⟨(monoC true 5 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 21 42 8 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54680061) (.fork (leaf 4301323) (leaf 97318390243373))) (.fork (.fork (leaf 4407803) (leaf 4309293)) (.fork (leaf 4268551) (leaf 56630151028807)))) (.fork (.fork (leaf 4506085) (.fork (leaf 55433817) (leaf 41877512257))) (.fork (.fork (leaf 110510650499207) (leaf 435857973953)) (.fork (leaf 121510062301261) (leaf 4391281))))) :=
  ⟨⟨⟨(monoC true 11 4 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),⟨(monoC true 15 6 (by decide)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57269049) (.fork (leaf 1064700371882249584611865968782) (leaf 35737416605713))) (.fork (.fork (leaf 4243739) (leaf 812149115899509319876720771140)) (.fork (leaf 4506089) (leaf 123709622067353)))) (.fork (.fork (leaf 56351433) (.fork (leaf 54335955) (leaf 62128917192781))) (.fork (.fork (leaf 96218610196615) (leaf 476799378221)) (.fork (leaf 96218744414255) (leaf 141304358985919))))) :=
  ⟨⟨⟨(monoC true 25 8 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 20 7 (by decide)),⟨(monoC true 9 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70927023808625) (.fork (leaf 55827081) (leaf 43488321625))) (.fork (.fork (leaf 136905641074869) (leaf 123705863905425)) (.fork (leaf 472369652513) (leaf 38655893521)))) (.fork (.fork (leaf 132507191861423) (.fork (leaf 990414902064898750246649135120) (leaf 55024167))) (.fork (.fork (leaf 4309291) (leaf 1247920940039705221737177612408)) (.fork (leaf 4571563) (leaf 140204578398331))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel)),⟨(monoC true 17 8 (by decide)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(incC true 27 55 10 (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 742796666782183246296282071052) (.fork (leaf 125907840344261) (leaf 61029808365607))) (.fork (.fork (leaf 117110136316053) (leaf 452771472107)) (.fork (leaf 139103053717709) (leaf 4473223)))) (.fork (.fork (leaf 53002939) (.fork (leaf 121510062301381) (leaf 4227441))) (.fork (.fork (leaf 467805692693) (leaf 1064700371882245078263190896686)) (.fork (leaf 26941189365777) (leaf 698225385127853240133640929290))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 2 4 1 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 24 49 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62129722466349) (.fork (leaf 15935667331822084195) (leaf 1010224360840251973481186525208))) (.fork (.fork (leaf 460288582399) (leaf 681)) (.fork (leaf 96217938927759) (leaf 475322802985)))) (.fork (.fork (leaf 4522493) (.fork (leaf 4235779) (leaf 55777923))) (.fork (.fork (leaf 43085619283) (leaf 53746059)) (.fork (leaf 54428711542787) (leaf 138005152948451))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 19 38 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 40133315338245) (.fork (leaf 136903761928345) (leaf 4473289))) (.fork (.fork (leaf 16223910910703919227) (leaf 56711925)) (.fork (leaf 47245819920) (leaf 133606032564323)))) (.fork (.fork (leaf 132505178579089) (.fork (leaf 137997098901611) (leaf 103915459813421))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 70927023825007)) (.fork (leaf 66528037642343) (leaf 100615582834823))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42414448713) (.fork (leaf 110512261177481) (leaf 66528306044981))) (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 757673105447744466510940487698)) (.fork (leaf 62129856897103) (leaf 16512158879041675419)))) (.fork (.fork (leaf 138004481728683) (.fork (leaf 4571545) (leaf 56498907))) (.fork (.fork (leaf 124802288148579) (leaf 54483429)) (.fork (leaf 931005867666333557036501631032) (leaf 478410187567))))) :=
  ⟨⟨⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 37933755179011) (.fork (leaf 131403384971311) (leaf 70926889590897))) (.fork (.fork (leaf 136904835899593) (leaf 55990941)) (.fork (leaf 44025258081) (leaf 35738221977645)))) (.fork (.fork (leaf 112711552966797) (.fork (leaf 4440565) (leaf 57826173))) (.fork (.fork (leaf 134702322573365) (leaf 134702322065461)) (.fork (leaf 91818415939715) (leaf 1193447346517305449837751713954))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (bothC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4424081) (.fork (leaf 451160662759) (leaf 139105066262651))) (.fork (.fork (leaf 4522489) (leaf 4456873)) (.fork (leaf 58384765) (leaf 70925010083873)))) (.fork (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 64328208916533) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 470624609051) (leaf 97318524526737)) (.fork (leaf 4276531) (leaf 136904298930389))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),⟨(incC true 13 26 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 61 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 62129856700463) (leaf 139104127590573))) (.fork (.fork (leaf 463107498759) (leaf 4456929)) (.fork (leaf 132506252353743) (leaf 58384657)))) (.fork (.fork (leaf 72020360470531) (.fork (leaf 95119232573485) (leaf 138004481400955))) (.fork (.fork (leaf 4243757) (leaf 886434585716887172541300916262)) (.fork (leaf 4440549) (leaf 55417431))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 21 42 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4555189) (.fork (leaf 41743278143) (leaf 84122371432583))) (.fork (.fork (leaf 53188935) (leaf 4334095)) (.fork (leaf 57252663) (leaf 141304224751857)))) (.fork (.fork (leaf 16512123694669062235) (.fork (leaf 1010224359954776731096469012504) (leaf 56335047))) (.fork (.fork (leaf 124801751228515) (leaf 5014111)) (.fork (leaf 113810124955783) (leaf 54319569))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel)),⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 1 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62127843418185) (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117))) (.fork (.fork (leaf 476665144109) (leaf 141304358985967)) (.fork (leaf 54628696190) (leaf 132506789404873)))) (.fork (.fork (leaf 55810695) (.fork (leaf 440556167885) (leaf 29140078338053))) (.fork (.fork (leaf 827006209981051255601953849358) (leaf 139104933028021)) (.fork (leaf 472235418401) (leaf 140203907735759))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 17 7 (by decide)),⟨(incC true 6 13 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 27 55 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 133606166782051) (.fork (leaf 54893079) (leaf 132506252353681))) (.fork (.fork (leaf 137997233119339) (leaf 1247918824308831417896466317432)) (.fork (leaf 58384719) (leaf 140204578791547)))) (.fork (.fork (.fork (leaf 4473299) (leaf 124808731320451)) (.fork (leaf 65428391780451) (leaf 128108474425541))) (.fork (.fork (leaf 452637237995) (leaf 134702322327605)) (.fork (leaf 4972590) (leaf 123709890863261))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel)),⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(endC h 38 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 14 28 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407687) (.fork (leaf 911196409186092210184164016176) (leaf 4538781))) (.fork (.fork (leaf 467671458581) (leaf 131404458745903)) (.fork (leaf 141304358969585) (leaf 26941189365801)))) (.fork (.fork (leaf 136905775325399) (.fork (leaf 62129722662957) (leaf 48933703852041))) (.fork (.fork (leaf 460154348287) (leaf 679)) (.fork (leaf 96216999387271) (leaf 1143923699357457876775989264462))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 24 49 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 19 38 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62127843434569) (.fork (leaf 4571565) (leaf 4465183))) (.fork (.fork (leaf 118210990497927) (leaf 66527500738633)) (.fork (leaf 53689057392) (leaf 455858856691)))) (.fork (.fork (leaf 43433863553039) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169))) (.fork (.fork (leaf 4555249) (leaf 123709622395033)) (.fork (leaf 16476112489837125755) (leaf 56695539))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 127008962797667) (.fork (leaf 54712833) (leaf 4309289))) (.fork (.fork (leaf 132506252353741) (leaf 137997233135739)) (.fork (leaf 95118829920301) (leaf 1158785629216065251710269030484)))) (.fork (.fork (leaf 4391293) (.fork (leaf 100615985504407) (leaf 92919001391241))) (.fork (.fork (leaf 1025081454921766890906921844766) (leaf 141303956250849)) (.fork (leaf 136904298930391) (leaf 4374811))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel)),⟨(monoC true 11 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16223858129850556443) (.fork (leaf 138004750229731) (leaf 4522393))) (.fork (.fork (leaf 124801482776643) (leaf 1188499817268455151218130681952)) (.fork (leaf 123709085573325) (leaf 931005867666333557035696324664)))) (.fork (.fork (leaf 4456951) (.fork (leaf 127004935774343) (leaf 478275953455))) (.fork (.fork (leaf 140204578824415) (leaf 70927023743041)) (.fork (leaf 132506789388489) (leaf 55974555))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 101717107974297) (.fork (leaf 95118293082253) (leaf 1238016210762704572061983604852))) (.fork (.fork (leaf 57809787) (leaf 762606125262424593148619816980)) (.fork (leaf 78624276406403) (leaf 140203773255855)))) (.fork (.fork (leaf 881482221023039860632889884708) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 451026428647) (leaf 4473337)) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 28 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407723) (.fork (leaf 841863304062557166928214507588) (leaf 139105067032699))) (.fork (.fork (leaf 119311441764563) (leaf 65427989127267)) (.fork (leaf 50064736314) (leaf 4588003)))) (.fork (.fork (leaf 55237185) (.fork (leaf 134702859460661) (leaf 40266702889))) (.fork (.fork (leaf 139103322218709) (leaf 109411541508227)) (.fork (leaf 911196409186092210183895384112) (leaf 112705378295821))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 14 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440477) (.fork (leaf 57072417) (leaf 131403384938543))) (.fork (.fork (leaf 136904835670185) (leaf 56154801)) (.fork (leaf 45099130993) (leaf 35738356146207)))) (.fork (.fork (leaf 443375084243) (.fork (leaf 1143928535577249675704961974350) (leaf 62127843434573))) (.fork (.fork (leaf 140204444672215) (leaf 57990033)) (.fork (leaf 4489645) (leaf 1257824460501553204927940493436))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel)),⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 8 16 3 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522453) (.fork (leaf 66528037642341) (leaf 53286355050))) (.fork (.fork (leaf 118209782145159) (leaf 55630449)) (.fork (leaf 1084509830141125496230477217846) (leaf 140202833862863)))) (.fork (.fork (leaf 4489713) (.fork (leaf 123705863954585) (leaf 97318390276241))) (.fork (.fork (leaf 67626072694811) (leaf 119311307448473)) (.fork (leaf 61029808201775) (leaf 127008827564131))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4538849) (.fork (leaf 447939044063) (leaf 123709085556937))) (.fork (.fork (leaf 141303956299993) (leaf 103915728511021)) (.fork (leaf 4440571) (leaf 4358445)))) (.fork (.fork (leaf 4555237) (.fork (leaf 42334217674757) (leaf 625))) (.fork (.fork (leaf 92919001325703) (leaf 141304224686305)) (.fork (leaf 62126769446957) (leaf 4292891))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel)),⟨(incC true 11 22 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 461630923525) (.fork (leaf 673482905652448238364382052364) (leaf 445120127705))) (.fork (.fork (leaf 58219437) (leaf 140204578889967)) (.fork (leaf 136904835915945) (leaf 457335431929)))) (.fork (.fork (leaf 4571575) (.fork (leaf 649) (leaf 30239724216359))) (.fork (.fork (leaf 827006209981051255601953849414) (leaf 139104664461493)) (.fork (leaf 577) (leaf 4563499))))) :=
  ⟨⟨⟨(incC true 20 41 7 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56875785) (.fork (leaf 46734412161093) (leaf 133606435217507))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 55040553)) (.fork (leaf 4358443) (leaf 137996964618331)))) (.fork (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 1049843277800703140339202981928) (leaf 97318390292525))) (.fork (.fork (leaf 138005018534011) (leaf 97318389293101)) (.fork (leaf 65427854876743) (leaf 4440501))))) :=
  ⟨⟨⟨(monoC true 23 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4505991) (.fork (leaf 4260209) (leaf 88521357615247))) (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 141304358904033)) (.fork (leaf 62125695688749) (leaf 1208304440598833875863278780520)))) (.fork (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 4366867) (leaf 46173003905))) (.fork (.fork (leaf 124806046703747) (leaf 58039191)) (.fork (leaf 4268551) (leaf 4555261))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 135804250415303) (.fork (leaf 643) (leaf 53762445))) (.fork (.fork (leaf 54429248413699) (leaf 4440525)) (.fork (leaf 138005287166179) (leaf 123705863938201)))) (.fork (.fork (leaf 57629541) (.fork (leaf 4465183) (leaf 4506057))) (.fork (.fork (leaf 464584073995) (leaf 47380054034)) (.fork (leaf 125909316690019) (leaf 54843921))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 27 8 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 7 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 737863646672391243276268879882) (.fork (leaf 132506252353737) (leaf 137997098901595))) (.fork (.fork (leaf 58384705) (leaf 1158785629363652716749034913876)) (.fork (leaf 62129454243913) (leaf 633)))) (.fork (.fork (leaf 110512261243017) (.fork (leaf 437468783299) (leaf 112713163448397))) (.fork (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616)) (.fork (leaf 4489631) (leaf 57432909))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 31 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel)),⟨(incC true 4 8 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 99517815234611) (.fork (leaf 89619258433539) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 62129856897071) (leaf 132507057823917)) (.fork (leaf 87421711769627) (leaf 56515293)))) (.fork (.fork (leaf 1105924) (.fork (leaf 1188490447982663666200514658400) (leaf 54499815))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 127005338427527)) (.fork (leaf 7129) (leaf 1262776220732490710621275799678))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,⟨(limitC h true),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136904835899561) (.fork (leaf 657) (leaf 473711993635))) (.fork (.fork (leaf 103916265447477) (leaf 109410601984131)) (.fork (leaf 112705378295877) (leaf 56924943)))) (.fork (.fork (.fork (leaf 49259331630) (leaf 55531042086981)) (.fork (leaf 4407779) (leaf 4456849))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4555257) (leaf 4473257))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩⟩,⟨⟨⟨(carry (missingC h 22 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4588025))) (.fork (.fork (leaf 46734412128261) (leaf 4440547)) (.fork (leaf 4489617) (leaf 101716973625397)))) (.fork (.fork (leaf 39729766433) (.fork (leaf 37934023614467) (leaf 66526426882121))) (.fork (.fork (leaf 4407807) (leaf 70926889590849)) (.fork (leaf 16084282273381965851) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 56007327) (.fork (leaf 44562194537) (leaf 68723570810925))) (.fork (.fork (leaf 123710025212121) (leaf 57842559)) (.fork (leaf 62129454243881) (leaf 713101823203087120943374598160)))) (.fork (.fork (leaf 68727329300533) (.fork (leaf 1228109365533442170262822191216) (leaf 4522399))) (.fork (.fork (leaf 470490374939) (leaf 97318524526761)) (.fork (leaf 107211444477955) (leaf 1129071441495734758279360872520)))))) (.fork (.fork (.fork (.fork (leaf 139104396091565) (.fork (leaf 140200551768223) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 54516201)) (.fork (leaf 72018749857795) (leaf 138005018271867)))) (.fork (.fork (leaf 130303738617901) (.fork (leaf 125908377247941) (leaf 65427854876711))) (.fork (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676)) (.fork (leaf 41206341687) (leaf 114912724033677))))) (.fork (.fork (.fork (leaf 105014166282395) (.fork (leaf 57236277) (leaf 87421576536091))) (.fork (.fork (leaf 59930162339885) (leaf 141303956250857)) (.fork (leaf 1010224360840220446634527490072) (leaf 56318661)))) (.fork (.fork (leaf 103915996946589) (.fork (leaf 689) (leaf 62127843434513))) (.fork (.fork (leaf 475457037097) (leaf 4588029)) (.fork (leaf 96211495673895) (leaf 54225993848))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55794309) (.fork (leaf 4407735) (leaf 43219853397))) (.fork (.fork (leaf 440421933773) (leaf 66528440279127)) (.fork (leaf 138005018599635) (leaf 38118957065)))) (.fork (.fork (leaf 34636831121435) (.fork (leaf 4538825) (leaf 120409073868827))) (.fork (.fork (leaf 56728311) (leaf 4399639)) (.fork (leaf 125909316427875) (leaf 54860307))))) (.fork (.fork (.fork (leaf 95119231787051) (.fork (leaf 1247920940039696207939779362936) (leaf 58384713))) (.fork (.fork (leaf 4440491) (leaf 139105066770555)) (.fork (leaf 4407763) (leaf 4391291)))) (.fork (.fork (leaf 452503003883) (.fork (leaf 99516876496949) (leaf 601))) (.fork (.fork (leaf 109412615250051) (leaf 911196409186092210184163819568)) (.fork (leaf 467537224469) (leaf 70926621089857)))))) (.fork (.fork (.fork (.fork (leaf 673) (.fork (leaf 69823350956079) (leaf 141302345490649))) (.fork (.fork (leaf 44535523155985) (leaf 4506029)) (.fork (leaf 96211495673899) (leaf 69827243663423)))) (.fork (.fork (leaf 113812943986823) (.fork (leaf 455724622579) (leaf 1084509830362490931464203583542))) (.fork (.fork (leaf 42817151055) (leaf 123710025097375)) (.fork (leaf 4506097) (leaf 470893077275))))) (.fork (.fork (.fork (leaf 132503030833321) (.fork (leaf 67626072629275) (leaf 136903762026649))) (.fork (.fork (leaf 107213323526147) (leaf 102815008776219)) (.fork (leaf 28039358603267) (leaf 4227393)))) (.fork (.fork (leaf 4563499) (.fork (leaf 54696447) (leaf 132505178579145))) (.fork (.fork (leaf 58384681) (leaf 97318390046765)) (.fork (leaf 4489723) (leaf 4374829)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 51809779796) (leaf 56630687899719))) (.fork (.fork (leaf 4588005) (leaf 55450203)) (.fork (leaf 42145980485) (leaf 110511187370119)))) (.fork (.fork (leaf 114912723574861) (.fork (leaf 57285435) (leaf 4407727))) (.fork (.fork (leaf 62125695672337) (leaf 4325659)) (.fork (leaf 4456857) (leaf 56367819))))) (.fork (.fork (.fork (leaf 124801751244899) (.fork (leaf 62127843418129) (leaf 1242968575382764907675556429942))) (.fork (.fork (leaf 100616656707719) (leaf 476933612333)) (.fork (leaf 48934106603593) (leaf 140204578889951)))) (.fork (.fork (leaf 96214717030447) (.fork (leaf 70927023808577) (leaf 128108608430249))) (.fork (.fork (leaf 43756789853) (leaf 94018647187587)) (.fork (leaf 53926305) (leaf 139104664330421)))))) (.fork (.fork (.fork (.fork (leaf 48453926946) (.fork (leaf 55530505183301) (leaf 129207851573347))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 450892194535)) (.fork (leaf 4374827) (leaf 4424185)))) (.fork (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 58384741) (leaf 4571561))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 139105067229307)) (.fork (leaf 1153833264669805403740172337234) (leaf 49796268086))))) (.fork (.fork (.fork (leaf 4506083) (.fork (leaf 4538769) (leaf 134702591025205))) (.fork (.fork (leaf 40132468775) (leaf 112706183635021)) (.fork (leaf 4407791) (leaf 1020129090227928585098253926428)))) (.fork (.fork (leaf 57056031) (.fork (leaf 70926889525313) (leaf 15940131898786537499))) (.fork (.fork (leaf 136905372803241) (leaf 136901614280873)) (.fork (leaf 44964896879) (leaf 44535523156041))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440533) (.fork (leaf 66527500754985) (leaf 135805190037703))) (.fork (.fork (leaf 118208171532423) (leaf 55614063)) (.fork (leaf 140202833862871) (leaf 53565813)))) (.fork (.fork (leaf 4227361) (.fork (leaf 88521357598865) (leaf 57465681))) (.fork (.fork (leaf 132503030849709) (leaf 67626206978075)) (.fork (leaf 123709622493337) (leaf 1129066605497276867736515969096))))) (.fork (.fork (.fork (leaf 16480603444543774819) (.fork (leaf 130307497500845) (leaf 56548065))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 54663675)) (.fork (leaf 732911281978543932467369525284) (leaf 4276601)))) (.fork (.fork (leaf 72022507954179) (.fork (leaf 130303739125805) (leaf 1252872095844639916863203786938))) (.fork (.fork (leaf 4292909) (leaf 51407077454)) (.fork (leaf 4473317) (leaf 623)))))) (.fork (.fork (.fork (.fork (leaf 92918464454791) (.fork (leaf 121510062301325) (leaf 105014032031895))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 141304224751841)) (.fork (leaf 62125695672361) (leaf 123709622509781)))) (.fork (.fork (leaf 4210971) (.fork (leaf 1010214688548219814063071363096) (leaf 42686259806))) (.fork (.fork (leaf 70927023349823) (leaf 113811198697607)) (.fork (leaf 444985893593) (leaf 4489679))))) (.fork (.fork (.fork (leaf 44535388905489) (.fork (leaf 100617059377319) (leaf 58203051))) (.fork (.fork (leaf 141304358985951) (leaf 457201197817)) (.fork (leaf 4522423) (leaf 55528894341157)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 57662313) (leaf 4530727))) (.fork (.fork (leaf 140203907735727) (leaf 464852542219)) (.fork (leaf 48051224604) (leaf 990414902064898750246514917392))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292907) (.fork (leaf 137997233119323) (leaf 1247920940039705221736103870584))) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 58384725)) (.fork (leaf 140204578660475) (leaf 70926889607261)))) (.fork (.fork (leaf 117111747322053) (.fork (leaf 50601672770) (leaf 99516339658901))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 4972718)) (.fork (leaf 911196409186092210184164016208) (leaf 57105189))))) (.fork (.fork (.fork (leaf 141304358969569) (.fork (leaf 35737416622125) (leaf 68727060930605))) (.fork (.fork (leaf 15940171481205268579) (leaf 56187573)) (.fork (leaf 45636067449) (leaf 443643552467)))) (.fork (.fork (leaf 44535523123217) (.fork (leaf 58022805) (leaf 4489725))) (.fork (.fork (leaf 96214716899371) (leaf 127007083520135)) (.fork (leaf 53823291506) (leaf 641)))))) (.fork (.fork (.fork (.fork (leaf 128106594902153) (.fork (leaf 69827109511271) (leaf 4588017))) (.fork (.fork (leaf 57613155) (leaf 22541129293829)) (.fork (leaf 132503030833297) (leaf 136904298930329)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4456905) (leaf 16228415060087103611))) (.fork (.fork (leaf 464449839883) (leaf 4325697)) (.fork (leaf 129207986053219) (leaf 448207512287))))) (.fork (.fork (.fork (leaf 123709085556881) (.fork (leaf 137997098901619) (leaf 4588027))) (.fork (.fork (leaf 70927023825015) (leaf 52212482138)) (.fork (leaf 437334549187) (leaf 121509793800269)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 1228113899115946189564484649072) (leaf 4407711))) (.fork (.fork (leaf 123709622509721) (leaf 76425118900227)) (.fork (leaf 69826572574823) (leaf 16516663028424859803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538777) (.fork (leaf 105015642808479) (leaf 124801482776611))) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 62127843385361)) (.fork (leaf 100617059360903) (leaf 58399683)))) (.fork (.fork (leaf 11545476112387) (.fork (leaf 140204578824383) (leaf 132506789388457))) (.fork (.fork (leaf 136901614297269) (leaf 112711552868493)) (.fork (leaf 53959077) (leaf 56628540153895))))) (.fork (.fork (.fork (leaf 473577759523) (.fork (leaf 99517816021045) (leaf 56908557))) (.fork (.fork (leaf 48856629288) (leaf 55073325)) (.fork (leaf 935920755438411884356153589818) (leaf 4497955)))) (.fork (.fork (leaf 4424105) (.fork (leaf 58384761) (leaf 4555177))) (.fork (.fork (leaf 140204713140347) (leaf 55530505150469)) (.fork (leaf 4506001) (leaf 57729259741193)))))) (.fork (.fork (.fork (.fork (leaf 101716973494325) (.fork (leaf 593) (leaf 4276533))) (.fork (.fork (leaf 138003407855771) (leaf 1223161534459014884902752075886)) (.fork (leaf 105015105871919) (leaf 4432411)))) (.fork (.fork (leaf 16079778123998781467) (.fork (leaf 136905372803273) (leaf 101716973658265))) (.fork (.fork (leaf 665) (leaf 35738356211759)) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172))))) (.fork (.fork (.fork (leaf 66527500755017) (.fork (leaf 52883652708) (leaf 100615985488007))) (.fork (.fork (leaf 455456154355) (leaf 123710025162959)) (.fork (leaf 68727329169461) (leaf 1228113899115955198964373258352)))) (.fork (.fork (leaf 57449295) (.fork (leaf 69826572574767) (leaf 132507057627309))) (.fork (.fork (leaf 56531679) (leaf 792339658304644129070137081888)) (.fork (leaf 4424161) (leaf 54532587)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72019286728707) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 55401045) (leaf 615)) (.fork (leaf 4571527) (leaf 114912724033613)))) (.fork (.fork (leaf 4309361) (.fork (leaf 122606352326811) (leaf 1064700371365736244199323451438))) (.fork (.fork (leaf 35737416605737) (leaf 68726792233005)) (.fork (leaf 16516627844052246619) (leaf 139100905971885))))) (.fork (.fork (.fork (leaf 124801482793059) (.fork (leaf 5014110) (leaf 96217938911367))) (.fork (.fork (leaf 54303183) (leaf 4407759)) (.fork (leaf 99517413531813) (leaf 58186665)))) (.fork (.fork (leaf 141304358985975) (.fork (leaf 54494462076) (leaf 457066963705))) (.fork (.fork (leaf 645) (leaf 29140078370853)) (.fork (leaf 66528440279095) (leaf 138005018599603)))))) (.fork (.fork (.fork (.fork (leaf 57645927) (.fork (leaf 40134925950981) (leaf 68725718556749))) (.fork (.fork (leaf 569) (leaf 4587977)) (.fork (leaf 132507192058031) (leaf 464718308107)))) (.fork (.fork (leaf 46732801122309) (.fork (leaf 129208120270947) (leaf 54876693))) (.fork (.fork (leaf 4210987) (leaf 132505178546321)) (.fork (leaf 137997233119347) (leaf 1247920940039705215139034103928))))) (.fork (.fork (.fork (leaf 58384717) (.fork (leaf 140204578857083) (leaf 44535388905541))) (.fork (.fork (leaf 134705812644067) (leaf 55253571)) (.fork (leaf 139103322218701) (leaf 965653078595662189055595044870)))) (.fork (.fork (leaf 911196408632676376074215096368) (.fork (leaf 57088803) (leaf 66526426865737))) (.fork (.fork (leaf 67627146567723) (leaf 56171187)) (.fork (leaf 45501833335) (leaf 87420906365063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 443509318355) (.fork (leaf 58006419) (leaf 4440573))) (.fork (.fork (leaf 4587989) (leaf 1084509830362490931464203714614)) (.fork (leaf 639) (leaf 140202833862815)))) (.fork (.fork (leaf 4530727) (.fork (leaf 123705863954577) (leaf 136904298930377))) (.fork (.fork (leaf 16480616639220310139) (leaf 120407194820635)) (.fork (leaf 46843117578) (leaf 4260161))))) (.fork (.fork (.fork (leaf 4588001) (.fork (leaf 448073278175) (leaf 114912724066449))) (.fork (.fork (leaf 58384685) (leaf 130304007577645)) (.fork (leaf 1158785629363639204299945443412) (leaf 51944013910)))) (.fork (.fork (leaf 131407277777123) (.fork (leaf 87421443301511) (leaf 629))) (.fork (.fork (leaf 110512261111943) (leaf 822024830477183337389646970892)) (.fork (leaf 4342043) (leaf 16228362279233740827)))))) (.fork (.fork (.fork (.fork (leaf 138004616012003) (.fork (leaf 4473241) (leaf 461765157637))) (.fork (.fork (leaf 124802288115811) (leaf 1188499817268446144018875940960)) (.fork (leaf 445254361817) (leaf 114912858317001)))) (.fork (.fork (leaf 931005867666333555936184696888) (.fork (leaf 4407799) (leaf 58383297))) (.fork (.fork (leaf 66526426882133) (leaf 136905372803301)) (.fork (leaf 55958169) (leaf 101717107974313))))) (.fork (.fork (.fork (leaf 653) (.fork (leaf 53942691) (leaf 56628003282983))) (.fork (.fork (leaf 134705544077493) (leaf 99513654485013)) (.fork (leaf 4596271) (leaf 56892171)))) (.fork (.fork (.fork (leaf 42336097181701) (leaf 129207851311203)) (.fork (leaf 990414901474535384244131266576) (leaf 55056939))) (.fork (.fork (leaf 137996964552795) (leaf 4456953)) (.fork (leaf 1049843277800734667185996464168) (leaf 58384743)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 841863303177095435342177665044) (leaf 139105067163771))) (.fork (.fork (leaf 95115071070253) (leaf 4596271)) (.fork (leaf 4571537) (leaf 452368769771)))) (.fork (.fork (leaf 103915996749877) (.fork (leaf 599) (leaf 123709890928845))) (.fork (.fork (leaf 112713566560333) (leaf 911196409186092209084383756336)) (.fork (leaf 85218258313243) (leaf 67627280851043))))) (.fork (.fork (.fork (leaf 15935627749403353115) (.fork (leaf 132506789159081) (leaf 56138415))) (.fork (.fork (leaf 136901614280857) (leaf 671)) (.fork (leaf 69823350956087) (leaf 473980461859)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4473301) (leaf 57731273269289))) (.fork (.fork (leaf 118209782210711) (leaf 455590388467)) (.fork (leaf 1084509830362490931463398277174) (leaf 5218380)))))) (.fork (.fork (.fork (.fork (leaf 123710025162911) (.fork (leaf 53582199) (leaf 4260129))) (.fork (.fork (leaf 4456945) (leaf 470758843163)) (.fork (leaf 67626341195803) (leaf 136903762026697)))) (.fork (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 16476099295160590435) (leaf 139104127393965))) (.fork (.fork (leaf 463241732871) (leaf 125909315919971)) (.fork (leaf 792339655980340863884071403552) (leaf 4522465))))) (.fork (.fork (.fork (leaf 54680061) (.fork (leaf 4301323) (leaf 97318390243373))) (.fork (.fork (leaf 4407803) (leaf 4309293)) (.fork (leaf 4268551) (leaf 56630151028807)))) (.fork (.fork (leaf 4506085) (.fork (leaf 55433817) (leaf 41877512257))) (.fork (.fork (leaf 110510650499207) (leaf 435857973953)) (.fork (leaf 121510062301261) (leaf 4391281))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57269049) (.fork (leaf 1064700371882249584611865968782) (leaf 35737416605713))) (.fork (.fork (leaf 4243739) (leaf 812149115899509319876720771140)) (.fork (leaf 4506089) (leaf 123709622067353)))) (.fork (.fork (leaf 56351433) (.fork (leaf 54335955) (leaf 62128917192781))) (.fork (.fork (leaf 96218610196615) (leaf 476799378221)) (.fork (leaf 96218744414255) (leaf 141304358985919))))) (.fork (.fork (.fork (leaf 70927023808625) (.fork (leaf 55827081) (leaf 43488321625))) (.fork (.fork (leaf 136905641074869) (leaf 123705863905425)) (.fork (leaf 472369652513) (leaf 38655893521)))) (.fork (.fork (leaf 132507191861423) (.fork (leaf 990414902064898750246649135120) (leaf 55024167))) (.fork (.fork (leaf 4309291) (leaf 1247920940039705221737177612408)) (.fork (leaf 4571563) (leaf 140204578398331)))))) (.fork (.fork (.fork (.fork (leaf 742796666782183246296282071052) (.fork (leaf 125907840344261) (leaf 61029808365607))) (.fork (.fork (leaf 117110136316053) (leaf 452771472107)) (.fork (leaf 139103053717709) (leaf 4473223)))) (.fork (.fork (leaf 53002939) (.fork (leaf 121510062301381) (leaf 4227441))) (.fork (.fork (leaf 467805692693) (leaf 1064700371882245078263190896686)) (.fork (leaf 26941189365777) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 62129722466349) (.fork (leaf 15935667331822084195) (leaf 1010224360840251973481186525208))) (.fork (.fork (leaf 460288582399) (leaf 681)) (.fork (leaf 96217938927759) (leaf 475322802985)))) (.fork (.fork (leaf 4522493) (.fork (leaf 4235779) (leaf 55777923))) (.fork (.fork (leaf 43085619283) (leaf 53746059)) (.fork (leaf 54428711542787) (leaf 138005152948451)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 40133315338245) (.fork (leaf 136903761928345) (leaf 4473289))) (.fork (.fork (leaf 16223910910703919227) (leaf 56711925)) (.fork (leaf 47245819920) (leaf 133606032564323)))) (.fork (.fork (leaf 132505178579089) (.fork (leaf 137997098901611) (leaf 103915459813421))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 70927023825007)) (.fork (leaf 66528037642343) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 42414448713) (.fork (leaf 110512261177481) (leaf 66528306044981))) (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 757673105447744466510940487698)) (.fork (leaf 62129856897103) (leaf 16512158879041675419)))) (.fork (.fork (leaf 138004481728683) (.fork (leaf 4571545) (leaf 56498907))) (.fork (.fork (leaf 124802288148579) (leaf 54483429)) (.fork (leaf 931005867666333557036501631032) (leaf 478410187567)))))) (.fork (.fork (.fork (.fork (leaf 37933755179011) (.fork (leaf 131403384971311) (leaf 70926889590897))) (.fork (.fork (leaf 136904835899593) (leaf 55990941)) (.fork (leaf 44025258081) (leaf 35738221977645)))) (.fork (.fork (leaf 112711552966797) (.fork (leaf 4440565) (leaf 57826173))) (.fork (.fork (leaf 134702322573365) (leaf 134702322065461)) (.fork (leaf 91818415939715) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (leaf 4424081) (.fork (leaf 451160662759) (leaf 139105066262651))) (.fork (.fork (leaf 4522489) (leaf 4456873)) (.fork (leaf 58384765) (leaf 70925010083873)))) (.fork (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 64328208916533) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 470624609051) (leaf 97318524526737)) (.fork (leaf 4276531) (leaf 136904298930389))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 62129856700463) (leaf 139104127590573))) (.fork (.fork (leaf 463107498759) (leaf 4456929)) (.fork (leaf 132506252353743) (leaf 58384657)))) (.fork (.fork (leaf 72020360470531) (.fork (leaf 95119232573485) (leaf 138004481400955))) (.fork (.fork (leaf 4243757) (leaf 886434585716887172541300916262)) (.fork (leaf 4440549) (leaf 55417431))))) (.fork (.fork (.fork (leaf 4555189) (.fork (leaf 41743278143) (leaf 84122371432583))) (.fork (.fork (leaf 53188935) (leaf 4334095)) (.fork (leaf 57252663) (leaf 141304224751857)))) (.fork (.fork (leaf 16512123694669062235) (.fork (leaf 1010224359954776731096469012504) (leaf 56335047))) (.fork (.fork (leaf 124801751228515) (leaf 5014111)) (.fork (leaf 113810124955783) (leaf 54319569)))))) (.fork (.fork (.fork (.fork (leaf 62127843418185) (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117))) (.fork (.fork (leaf 476665144109) (leaf 141304358985967)) (.fork (leaf 54628696190) (leaf 132506789404873)))) (.fork (.fork (leaf 55810695) (.fork (leaf 440556167885) (leaf 29140078338053))) (.fork (.fork (leaf 827006209981051255601953849358) (leaf 139104933028021)) (.fork (leaf 472235418401) (leaf 140203907735759))))) (.fork (.fork (.fork (leaf 133606166782051) (.fork (leaf 54893079) (leaf 132506252353681))) (.fork (.fork (leaf 137997233119339) (leaf 1247918824308831417896466317432)) (.fork (leaf 58384719) (leaf 140204578791547)))) (.fork (.fork (.fork (leaf 4473299) (leaf 124808731320451)) (.fork (leaf 65428391780451) (leaf 128108474425541))) (.fork (.fork (leaf 452637237995) (leaf 134702322327605)) (.fork (leaf 4972590) (leaf 123709890863261))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407687) (.fork (leaf 911196409186092210184164016176) (leaf 4538781))) (.fork (.fork (leaf 467671458581) (leaf 131404458745903)) (.fork (leaf 141304358969585) (leaf 26941189365801)))) (.fork (.fork (leaf 136905775325399) (.fork (leaf 62129722662957) (leaf 48933703852041))) (.fork (.fork (leaf 460154348287) (leaf 679)) (.fork (leaf 96216999387271) (leaf 1143923699357457876775989264462))))) (.fork (.fork (.fork (leaf 62127843434569) (.fork (leaf 4571565) (leaf 4465183))) (.fork (.fork (leaf 118210990497927) (leaf 66527500738633)) (.fork (leaf 53689057392) (leaf 455858856691)))) (.fork (.fork (leaf 43433863553039) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169))) (.fork (.fork (leaf 4555249) (leaf 123709622395033)) (.fork (leaf 16476112489837125755) (leaf 56695539)))))) (.fork (.fork (.fork (.fork (leaf 127008962797667) (.fork (leaf 54712833) (leaf 4309289))) (.fork (.fork (leaf 132506252353741) (leaf 137997233135739)) (.fork (leaf 95118829920301) (leaf 1158785629216065251710269030484)))) (.fork (.fork (leaf 4391293) (.fork (leaf 100615985504407) (leaf 92919001391241))) (.fork (.fork (leaf 1025081454921766890906921844766) (leaf 141303956250849)) (.fork (leaf 136904298930391) (leaf 4374811))))) (.fork (.fork (.fork (leaf 16223858129850556443) (.fork (leaf 138004750229731) (leaf 4522393))) (.fork (.fork (leaf 124801482776643) (leaf 1188499817268455151218130681952)) (.fork (leaf 123709085573325) (leaf 931005867666333557035696324664)))) (.fork (.fork (leaf 4456951) (.fork (leaf 127004935774343) (leaf 478275953455))) (.fork (.fork (leaf 140204578824415) (leaf 70927023743041)) (.fork (leaf 132506789388489) (leaf 55974555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 101717107974297) (.fork (leaf 95118293082253) (leaf 1238016210762704572061983604852))) (.fork (.fork (leaf 57809787) (leaf 762606125262424593148619816980)) (.fork (leaf 78624276406403) (leaf 140203773255855)))) (.fork (.fork (leaf 881482221023039860632889884708) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 451026428647) (leaf 4473337)) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753))))) (.fork (.fork (.fork (leaf 4407723) (.fork (leaf 841863304062557166928214507588) (leaf 139105067032699))) (.fork (.fork (leaf 119311441764563) (leaf 65427989127267)) (.fork (leaf 50064736314) (leaf 4588003)))) (.fork (.fork (leaf 55237185) (.fork (leaf 134702859460661) (leaf 40266702889))) (.fork (.fork (leaf 139103322218709) (leaf 109411541508227)) (.fork (leaf 911196409186092210183895384112) (leaf 112705378295821)))))) (.fork (.fork (.fork (.fork (leaf 4440477) (.fork (leaf 57072417) (leaf 131403384938543))) (.fork (.fork (leaf 136904835670185) (leaf 56154801)) (.fork (leaf 45099130993) (leaf 35738356146207)))) (.fork (.fork (leaf 443375084243) (.fork (leaf 1143928535577249675704961974350) (leaf 62127843434573))) (.fork (.fork (leaf 140204444672215) (leaf 57990033)) (.fork (leaf 4489645) (leaf 1257824460501553204927940493436))))) (.fork (.fork (.fork (leaf 4522453) (.fork (leaf 66528037642341) (leaf 53286355050))) (.fork (.fork (leaf 118209782145159) (leaf 55630449)) (.fork (leaf 1084509830141125496230477217846) (leaf 140202833862863)))) (.fork (.fork (leaf 4489713) (.fork (leaf 123705863954585) (leaf 97318390276241))) (.fork (.fork (leaf 67626072694811) (leaf 119311307448473)) (.fork (leaf 61029808201775) (leaf 127008827564131)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538849) (.fork (leaf 447939044063) (leaf 123709085556937))) (.fork (.fork (leaf 141303956299993) (leaf 103915728511021)) (.fork (leaf 4440571) (leaf 4358445)))) (.fork (.fork (leaf 4555237) (.fork (leaf 42334217674757) (leaf 625))) (.fork (.fork (leaf 92919001325703) (leaf 141304224686305)) (.fork (leaf 62126769446957) (leaf 4292891))))) (.fork (.fork (.fork (leaf 461630923525) (.fork (leaf 673482905652448238364382052364) (leaf 445120127705))) (.fork (.fork (leaf 58219437) (leaf 140204578889967)) (.fork (leaf 136904835915945) (leaf 457335431929)))) (.fork (.fork (leaf 4571575) (.fork (leaf 649) (leaf 30239724216359))) (.fork (.fork (leaf 827006209981051255601953849414) (leaf 139104664461493)) (.fork (leaf 577) (leaf 4563499)))))) (.fork (.fork (.fork (.fork (leaf 56875785) (.fork (leaf 46734412161093) (leaf 133606435217507))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 55040553)) (.fork (leaf 4358443) (leaf 137996964618331)))) (.fork (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 1049843277800703140339202981928) (leaf 97318390292525))) (.fork (.fork (leaf 138005018534011) (leaf 97318389293101)) (.fork (leaf 65427854876743) (leaf 4440501))))) (.fork (.fork (.fork (leaf 4505991) (.fork (leaf 4260209) (leaf 88521357615247))) (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 141304358904033)) (.fork (leaf 62125695688749) (leaf 1208304440598833875863278780520)))) (.fork (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 4366867) (leaf 46173003905))) (.fork (.fork (leaf 124806046703747) (leaf 58039191)) (.fork (leaf 4268551) (leaf 4555261))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135804250415303) (.fork (leaf 643) (leaf 53762445))) (.fork (.fork (leaf 54429248413699) (leaf 4440525)) (.fork (leaf 138005287166179) (leaf 123705863938201)))) (.fork (.fork (leaf 57629541) (.fork (leaf 4465183) (leaf 4506057))) (.fork (.fork (leaf 464584073995) (leaf 47380054034)) (.fork (leaf 125909316690019) (leaf 54843921))))) (.fork (.fork (.fork (leaf 737863646672391243276268879882) (.fork (leaf 132506252353737) (leaf 137997098901595))) (.fork (.fork (leaf 58384705) (leaf 1158785629363652716749034913876)) (.fork (leaf 62129454243913) (leaf 633)))) (.fork (.fork (leaf 110512261243017) (.fork (leaf 437468783299) (leaf 112713163448397))) (.fork (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616)) (.fork (leaf 4489631) (leaf 57432909)))))) (.fork (.fork (.fork (.fork (leaf 99517815234611) (.fork (leaf 89619258433539) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 62129856897071) (leaf 132507057823917)) (.fork (leaf 87421711769627) (leaf 56515293)))) (.fork (.fork (leaf 1105924) (.fork (leaf 1188490447982663666200514658400) (leaf 54499815))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 127005338427527)) (.fork (leaf 7129) (leaf 1262776220732490710621275799678))))) (.fork (.fork (.fork (leaf 136904835899561) (.fork (leaf 657) (leaf 473711993635))) (.fork (.fork (leaf 103916265447477) (leaf 109410601984131)) (.fork (leaf 112705378295877) (leaf 56924943)))) (.fork (.fork (.fork (leaf 49259331630) (leaf 55531042086981)) (.fork (leaf 4407779) (leaf 4456849))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4555257) (leaf 4473257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [984185451792022408108281874,2432231888811823126,3961659608259595000986059673642,127596536630518583345,8451416384296690532723298359,559878120757257931113495510918467671,147384471650,109803245667,8212023098997335974059544684,36775956589,38923702382,43219193967,44830003312,45366939761,49125494898,51273240691,51810177140,52884050037,53957922934,55568732279,56105668728,56642605177,57179541626,58253414523,59327287420,60401160317,62548906110,64159715455,64696651904,66307461249,66844397698,68992143491,7933077041465602528099012741,1901354979463,1907260625032,127989809984170758282,15624128417435797,15575371702440086,1038482444534174224814233,303476245283290184458277049,1761687081150,122688147648,146312696001,150605435075,145238757572,93546141322454630607524528180994954336668687929544,146312433865,147384996042,281811264703101614960239757234191732941,329669071140211767414142190870798504145,117857095891,133426352340,34482156471225555627140485267067094,114098213079,88065688506734300762017215771376346345883749060831,118260847290719539432,103009051139467647226089,121467608145554378991,281815159004974887521045105129060307185,244597424051107799771622916636940865779,252573684006177816238196290913606439156,8153984033592630577723019511,281815158975264327168581929053797486840,265865153430275555696232120871325012217,148461097210,150606221565,1840079802622,3644632100508856551023087980808,328339924373105307060460657119346495753,15324652449206544,1797660381459,15320253865824532,309730488805485317272237347229064040727,145237709087,1798198038817,1798735696162,311057201673539447808240220712296157476,150605697317,148997968166,126769088193474859304,1846523040042,1852427899180,1834710438189,15223485031092534,14634074856263991,1786386157881,281811021314183953288591506789509632314,337644682622688423273093138116352282941,121467801659600867646,15421421283807552,148459786566,90882677945258400215863650415757043864726027766716370088718740224053575,123125328636371276104,145776218441,15131114779873610,126764729727234609485,4721985020816235739213540194724495855955,730416145139295392617681729139864373028979547398476116,70581075010332554258768285503832,1051739546661867618931036,147386044773,37808897559263344393583660550426983,123954087878666981738,15025548778312043,199394179373058743697148950166381138298,148458738043,114098475388,147386438013,122296565148254540161,135573836163,302758885974465707800659014206759751658288288135,127161046494980149641,1051739115552189626388874,8398524109233535368553402763,8345329897430965788102201740,8015285768086828388095988109,126372767029025149326,8068479389593587609841537423,8121673306248252010939912592,8148270264575584211489100177,38682441475266792854423040603865357403099547,1051738754028333201691051,128386126751916298670,8451413137669663191098036657,45110495644783211040979675639321012,1041729071504341245628859,121503834854666342845,126764681347112178110,123918058929422537152,4971874301383395579727426818497,8451413137669733559842214339,244591987909763624186192053007472300484,90989004122520579011160741663113041916900956967365,69235813985132034476676201386447,20402606547,1870148243924,285804709538530755002259443106017907157,69235813985132070505473220350423,271180767299596173564473761249782141401,70581075010332608579074835452381,225985960004830868458990729612585734622,15623750214062561,145237971433,120674974606304743915,69235813991036703948119510979056,303082726124846467286565897874597745137,170730656242,4736615763168766612058005986942802563572,4692738435204877347167925724912848835061,303082563865569638664074849975632400887,14730843690865144,135576195577,141476008442,69235815202176403069772645077500,69235818830280045900932190638591]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 170780799755135859207376845391680182387187891723826461197658544932063171121821208974544747959314920568421272828526896146716961981395759393692547027548631087299644614277297092148608276036320549876344866223583048044740857660287424549026980344994808626878998693608237581717991171306598046028210318817963276720319188279655563157742758501796094679242089054507309923850181873757528829847309536445781688925436369752591151105547712199578040784346112096397334093066566263413144972539781934853561117503449300942848850044503168445427823660701864441458336729141689770303021671997069800091837740238235216313986869620911834710232765719643149101152405167697558769735038237714458482362631452375105197357742868593342524357868389432541699659446392221688313187710847701976011213622078845931944810870057692642081080966067374574167791264545273692919193168447066690056031625277532859170131098429974914122936915808283725000561635126223466058618766483965553228186053193321146239113254914971416335028243789465072915525447509774529148121832416629495436682358608181393178628814895195316866124988463852756374542607672847819565726857828133250378096758216378117941121522468797564791693398116283026400711620880996479389701960664198945224827778442845627305548152393494389071978018263376791738377744193040451963110035994528622686838117639066607481383310112868577388902357363494820593835098476386746706528083305717719119460110353278466107809547669541570747890691579623858061184941695143814062550777925697624415032037625936177313357672998722721983656307791316507209297738266053092489568776978272790451572491463668301072318207926387828495111805329793395516099317361974341165567555968875931353159975955299054054369931650340607682578222241886473711584460592444254490906210282249362272470262849594357295192460119186055149360373338864239002761483356588060354198128525392509864604613444311847127841793681613293319366811345907331521077874789776629519569298520925824487487658995336161080927871970784364527167435636504795219777796456284532049498873517262092683098588084032466696186157314789938816095963185659761126984355509848973979026116314255435422314210351305953855599413160275284149361763180455997626140339624501758637567524656196727363918199783855986766742520778318726125723344681643886331269765983654567720703246269077968672374677750626045213291243469058264801424821927752602399368896177230112030522023094079126761662606276645450636744232966754659176552645812745428505444699128118792181784816634769806451187343490529223390636742694664372521532214590339456253646227483744005569843823653691211081279006113060878657543846901749728332966377090752807212054497030380620476903714110058431654617944463305234316955350490553328043613540175315507173163539227124093495732088476886753396211078404852285060280280993202367956924919150193910735578132496964241128660436541823669980317760239364712993517603664069385941588067640273871728482936719647458443790742927565375724133178865222666470370965535676749152152141026328263868013452371004640471913030303865251581239501524985509636386287841161724892619590114253955791160461996700674808345091877178754865683441940020350751374928725122142964305907440644042716840162368321515765512406830610372467525212396552773186157562657825274157601281975293170294437806857412283860615616644372306495950892465410830946790565703332496496646041246395338832615665839714905090304498714129745794525933374187688700731489447957353817284069263048462907763796206863857272200636643632720619070879906442750905107776218755301224869839713769271981916079074996443995761961048622445593471513136682)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [147387617803,43893531317140859200334999466349069,4736713942984869075854294350433337348623,129132827152,76006292801014731719675900597689718104484476097043,46710264347,148457951773,1038482426519775446143525,196735561082546016637584678490133959210,36997412994932236559293698757726765,1798197318190,1845984662087,1038482372476579113144904,1845986103882,1857798705739,42269611266746657269405941041074765,730416145139295398599856786899428540779917382645846611,2852329912262680086762054226522,271180036934751020713509114522490376796,244597423456874819511891398246761239133,1031694024579704590013024,133425566305,309730488805488944345852922407709413987,87698662417539290579647238662725874018695396102763,11169770107251326285539671846039855391872518576668458553644603773556,30506011840789485154589468643824247,64987088916301412103226778555003,8451637450077511537241461375,8207659807779973084289296443001086775107261060,8207659807780135383183833690955486638293357192,4833217762395335503453115126409,4991683760158820886944415486602,2432231873779438219,2432231880221889164,128386078372599272082,283144549279841255679351079270186554035,9833197860365142662722582444608522269206364668666198790844,124314375698778886847,281811264752620426343080500554430124738,4338039321449963725856814863043,3961699507091521129016755229382,4337971620718603565688125330119,123918058931033346767,4912455596463784758257938600656,303467979844908465599124181,8451637449356935600889205462,38682441475266792854423040459743572257477335,24015571421209230546577961925251801,29857420400348812579478538015904474,27585869709377320450984302746440413,3723878398533908730527935632094,40891873363221060489675868710015712,37970849813664483375029323816407777,34400759437766595860423767918645986,29857420399141067405525622757692131,24015403004543931401038843736167140,25962752096817538778953089885311717,25962742118342495460176383590798054,3961659608259324778411347677928,4912437462133768681051288769257,4516285764802221305012859179754,3307908780684086572792720855788,3307908780684086572792722690797,2693854246634682870958395888366,3644650234838908665829292249840,3248480404358026903089244672753,3644650234838872628229737812722,3644650234838908665822849798899,3723869935610413541557664486133,3367337155829698736967937299190,4991683760158784831759117456119,4991683760158820886948710454008,3723878398533908756920509666042,4516266421989107470946063880955,4516285765982939033116906623740,4753961791930654664802058638077,4753999269073784576075503768318,4753999269073820604872522732287,4635142517454610866992379990784,4635142516864261006841076126465,4991675297235325671585865274114,4635142517454556817199781778180,3723878398533872701730916668165,4338039321449963725853593113350,4338039320564501984921908876039,4338039321449963725856814338825,3961620920271913868842934473482,3961659608259595000986596545291,3961659608259595000986596676364,3961659605898141536976525071117,4575714142308998702819847901966,4575694797429831507103957062415,4753999269073820613670764811024,4912455596463820795857493037841,4912455596463820787054957564690,4912455596463820795857494086419,4912455596463820795851050586900,3367337155829644687171580990229,27585315112239720600590357585597206,11107018054345552226680508951688139331301643033,27585275498158020602459598824805146,36997383284371293782235699459920667,1810011362078,1810548298527,1834173502240,1869611307809,1881960846114,1894310384419,366884939498227134916754595730265314084,364226483506657303170946981609704624933,44461379309302662587322272380752678,45434994447018386152554990564086567,45435113311025921607346067968168744,44461557650050641426996599906439977,42999599746691952033254819246707498,42837340469862738669863241236419371,42512821916204311943080085215843116,578212002633638396551788109022761773,42513000181990477314493308056507182,4736722380576216223084564762222084166447,43486734183713736334517103643923248,38803245693227757678421519636638503999542065,2918428407213271075427887035313955492238130,44217990394058842542234905365320500,44218069622222537542325996582736694,44218049870799285927118155486925624,44218168734806821381909232891007802,528804429274477479485345816635347773,42269433000960491897992718200410943,41944914447302065171209562179834689,145238889282,145239806787,145240068932,43893095480028267547037878207058758,359574185521410097615783656898723418952,43893650181148394655126076870431562,359576944572955039761373216648038552396,150606680909,45515688248320401180953658309940047,45516064608692549449367529447625553,43080907650892724086363831092515667,43567507215594198805125342282715989,43567685481380364176538565123380055,147386372952,44542132587345121000604190248211290,148460835675,44866651141003547727387346268787549,44867027501375695995801217406473055,44867086978116139380684467528078177,148998230882,45029366006368604359283886634177379,140940972900,42594209048568778996280188279067494,142012093287,142014452584,42918648374063510722972253082227562,126296249811261002604,126332283006326477677,69235813992955435547764557419376,304718471401982783813959403412183591375729693554,558093268712135992523297119877665652,127989809983096886133,8615846824533484254498001782,123125280256248845176,36843219267795729181776880734129774940722044,554523564621892117937061686239761278,554523564621893003380777224298435456,37202557447264359055945085551459665806037891,308643500558245846717147167280380902523197821829,124710789224084607878,125539504332078912392,125503519518209741705,125539552713275216778,4586521565253371375722615702271308927885,127125013299914675087,127989761602974454672,119053577583770801042,119089610778836276116,66314175145525175133471957422999,120711007801370219418,66314182399080092821248616272796,120674974607915553694,120711007802981028768,4451598676104735335811523324466564273059,8100778310805555430850565030,543652193074331871110774166021542824,4480842665706313744695550046441532658602,36472992052585609469737219363277668569781166,3049092192575986951805936803254530428998576,2967424424514961720574726897470906058249139,2989202495997901782236382872346539223782326,3010980567480841843898038847222172389315513,3021869603222311874728866834659988972082108,3961699507091521096030601089982,34401264526975211570229864595395520,34401264526975211570229864594412482,281815159004980933183323050757121479620,34401264526975211516177872167637958,34401264523347696187571036261454791,34400789154372610601545474997752777,40080557174451331428278888808518602,25962128096456232452716146101064652,25962752021863695240988312292725710,25962752021863695186934120842269648,25962752021862809743218582783792082,40729594281769365617581106337092564,40729594281769217737377141439009749,20203310429922295510724108389651423,220661827365028850651958753277446886369,4912454387537766925862673224675,271180036934749811787599425701745005542,368214005145619254931012598587181634535,3005544026357473576047363135114132470993897,3049100169323353699370675084865398802060267,2983765954874533514385707160238499305460717,348271771372936963457483504523099313135,38803229741518084215638617454737763683701745,2967429076082324593615180072895991424291828,2967429742644047912125308513112351477240823,2967432401262328468139465179081774431310842,343619473387689757902320179812118107133,43081521724764273094795616854545407]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 65750635160898950856333890424167148799530256064887967230788269922830256054900181144227904585391839279074286790846559615425618970479480122393481753881580427355840746293295344102045863150229165647382468241392243667537341298391928241404323319943208255794369779195321297829036376486492622335709553256238760346663763580311374874712445495296119959530718299682654819162074830796827705331057885213212296343160125364968524163751980766769532255384242934074156440921152603611850663187766509006296193577841768725209907792071683424627720849781096874801623771702556529528942838727734483244204461938723325685792116598535163283614816569074223030217362459554674713915158806839237285860144699919876779546006728755150468646435950320129397654837309780423607540430207889511473226213125647191397158020803604720218857003462304405115214992929669976455169115388407895999231078177092058631822158325574650359541931798052675336011306426705964134690938479262685346622313967994546902780192860030083980084320846268222580079361117511775669000354904110230065121878318321440181653744529281265180602301185516754590104620159979012931085453635193745981521456332965163242832214334473043094121707222874313633834873710470561045476640102766845798001619982224937219303218165477160690530895286492592012248533594534930687633901998196972336164771274837757780692921083038387129872217641366537926539967323743006262223556463116883392415564403488631916154195116588717006031824527326201550227290087181405685979557032358658420603290227706933335460143543451285825786806683246391429662256056255986589362292394945140728817143218794279413922008640841301820075156606839014115182815076006985611924125135889651178174809060595563733052108792299515613812131946947266102899604507148199446159521462749672325550585271630073509442695058665229554931673517045294013359450055236771574681119754353332940688571307494931526197975409499413823961211916133505716460315337396845958269276723958950191676389971632333598954717594912979522483984789931253497140904914532548890308774518615419561517347140309966163917999553767029858958896861371661600742108658635943702375559912941665191103878606047652290269501175830468073184714083995183450066420968289928412918246537755959861104851215241825145315733666715721590327273565556998269792425558929367891086676914356921398783620914363549502273108046245223205050574613212819537757242788289922642947214109483195840310226254857828521494444598434892391692623541924803446740200609717679460262699642783927576285314371402048530587491168991506052938932114132689530746603239008641503670001503836317449723682960511981534145373554818111314590078561741292253198459192352468049296542834636109570289067866340347085501856690661669348129463469583132457155038912342568061597895890734751856097729565047473935283272450187252485189190549232930843682855377489690556703034869902770924163108011065592214516576165238400092505279491680310968320040878984927904784163724638804841968578082717956955952782049203792586884401326028332696932792090644973955696168598398579998574396767140508413363393493836316613081298981675687709047830311197578779421548514553736639009721321365270086485581913742013487241488119108361348948081248693469957355804012745094141167264654586529322552618690239748317405084038513642595887436831227101411745734498335600076238533460807221258777976538380756148678514698198437987410496347616446047796857659352296070245794032569278636143014639016263137580738178125345950211130054580722712804766953605481890602313639118560670388176350572454830170924582493125529065297980006042967999629026133860667939408870650925811734383712010450756204548627380925437814497629777044717366729311426407311767989823991676593122079968212476207033341921088579143224879877687302341784164982106168896642181674250196374649254375558472496611342111144131565701315334346349774884239858903958706)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [352924069358184169012646829234080519168,356911753345538916631358250414921552899,348937034487164901942389065456498054153,351594841362399253139743022173800174604,40242806535668758144696185444013070,212681753306747125441132805437084668949,1312281020086024712950247761180644427928599,730414683503842707470013374334550686873569741094622233,1132582020774673485057561870645615002915867,730416145139295399929084812394907570286338637953078301,536331471165348426989600091258328099,8207632574555659469516999989277182159923975207,659893331653958006471979160826178525357322985371863069931754394665,167594730113633065239581219208575520032272094870503719343146,69909253375505328485190044750893,8533844406189608695457748015,69691375927705657841269740213297,362234264541587750314951799998160933939,8207183557138646914501284916,4391782199221092138344946981743454426168,1807661689774316348168214275873845123879995,37970938956228087074861534895805502,1051738321682768973370439,8615847119681389467405227097,29856974733472189069246165476152412,317876058045839865010221306329915910777189340253,37676169351688511606930972831702649279714398,281816538684202956582497904731472630880,281816538684202956434923952141796217953,1051739150345117590459491,4736713131391332170481079675160967386216,536331471165347983907667657294451818,20586999988186816554472702741292082690351016495309493359,72352404875991699720210804913829025882222205539441,985574056089770304439594369315493324264567,5358034213089756912205003691128,20317609429012195673967410188381067412676878271118414978,8163058316718297840106513367656345928785990793,333656836356254643139224423114232534154,294727530661361976715965615893591193791919920268,40242836246231324307301269463536785,40242687687381390667784776989447315,559878120758468183801602772959040665,1393962083591657975272665940582864705295515,359576782283967649014792691971842217117,212686864563100137711684613937781183646,559878120776602071095822210579633311,3644632099475280368362979759264,32453598597003619623325372789298337,34401432944848993723449451262186658,38944762012252738395109119047931044,8425041082045989695397926053,565394975812547989158280073147684008,3010980567156293577258751758876491555902634,281815159004983351772886099363722728619,8424816769656296485252338860,8478009210553350222332925103,112692685562221422453917425194896618833640752834509375247127732,1041729107541934894617783,1048517509358860717888696,69909257002875335211928843457722,2464386533532305848337957360035328408707571630740670,38803245693227757678421519348375142498997439,38803245693227757678420338630653635521320129,29856826167367962137818616701555906,1508699382626204477849620033423120786559797512203146437,308768000409546273543840592496211931698878584009,319035490701515105785146853529234707658,225978901399467791160198382917081765067,766340221607808317678741907752102808027208518245127376,570911811031784087796875900380320977,38803245692984348953718776664379711219471572,570911811031785120832558426624693461,2967432401262328474184094277154920304841943,70581019603985004606720223253725,366884452631264963562583222862675186913,70581019604872646338391249360099,3971621166606895749334604190948,11419293827322253826093745420911149172354454757,2918428407213271075427886747050593991693542,196734100451948944288804873913742071020,38803229740544459223974146615461553366275309,281815159004980933183323050761953776878,291116347530664349402401326680346629359,38803229741518044597930287319503132826178800,317876058045839864891368178683899636210820617457,36961838242233895130197701898464453061612788,300704261042997081358267158326942554038743438581,64551321932919614194987965715702,9634907500484796991928062791745024442418074874,536106195769413075307653264970978560,1048517509090578805069057,9634907499821318967447870773651137788180698379,35536663516926800410136913878684941,8615847119681118952646284558,362234994718233369408034506071582577936,34400759437766595860423767918613777,4199311454657918706149969073428,359572968685790736892893469039371949334,40242836246226749388602029670438167,3021869602897763608088399082635996689437977,32453885830527166342785341260567841,8589250751613829999698679075,568949567130793450269223302164747556,212686297131011091915947022957229282601,34400957517845468795921689612588331,2314082280026759870725047651201911092253997,6106192650954706691718751085419825911500346727732819891503,3971572804703540149990449222969,359574915797112685091926811352596944186,1116259765843900762466087798420162444989758,8615833542823565050775147840,2945633723661923264226420812182642966238532,3307912407461527391279371556165,1631436289504751168270377260731622077106806908810007880,36722161153980922202489540573970851573896522,9590436695133930672463180956031398466312934734,123125231877737223503,281811264752620426343080500552014206288,212684349544309284904552044478621717843,329668097495413062167505083074109412737,196734181413226304626873256484921447810,3016412455170092964514090631175529414137219,93546141300671241969143102686305876856155222709636,69909260629505039908664060515718,5387824571549370783819202303367,51297025432267179002250944566925025441490312142223441750116726883938384752649803144,17886564385391348341092766447231302044158629267,69235817621356081910089396622743,70580937397474190655024633320861,70580937397621764607614309733795,13364121469896076758275440515008726061928750348742854088101,1502724033092785000145123452557653222171912210718856614,763346332381255921648207972329059644401120571638519220,2480459036722784841747571789385885664931569897412022,4480842665627085582181285708845841225143,960866083157786908860118726081225886270143510274708922,2221512845718262144488152022644055622817213,34400957516636542976307060436866495,32453915545923812704590622852650432,32453915510864815857366645963199937,80553924677041616943078183348073366783196692958853518541100483,285804384960600704945160139231764878789,4736600849695190477954437376736152622535,1200343727941772671467634082155428746525711697241707980,352920174848340596924504339824452703693,2464386533532305845092147893208485369949089902368206,22068044119972070678404813124146640,29856974723795912049418941108753874,37451935249949212018399276176320704443749843,2513356829225651000943386245091162480459826290595287,362234832528289651517136359332399617497,25962128089202529961073582353159642,82218700724635246427241720368632580538145467799015,149449337251928978863504550231205562160284434535914,2480176932105460650536237201162043019785214061811185,120309333018770788968587458448642512370,8073828106687545720126447846500142990609880565,659898153056634926764460675364199457749967191645405302810138285559,40242836246231324739686424162866680,2967430406040942752696154964602677319800313,167589513034350531552129522258651520773689947867998805825023]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2608309480172689304159452565321403647102919209152232864603197109001344916600716853004537323974187552833773081355288929576385945707829530934983868354576835071638252819063706138028735797821472676843982203661011305580986046589714041777537090092414611204953062101770800466624567154250959409867603641557377747042717961971441935329361665187475001012950922999318519557919183344123871251531705471700343357015777294174947607480615178340018848434669437855613808242961848890393860026231888004451971048511155406552596449098574509140808143117015189815077418594834868224753790584976316842895193735953760323206428357144173783117820547006677067244346636201309364072332358644346001473908935851021914854468643661626427318960872601773643292815454386367408185133084240966646519205271487916972713318039625912769337406868497336175994360586777161903407153966259627491294386395448306501587758823224066107769501534178879841073480889686441590183548558739583080056420927933329841347317032344877939660659422182966385567056771603180718585829637964761836509904630531779536922196479908687676778090291787216843731695404857061273009825194987615854500071177212951856755092283208550583474970547518844415208091466628485493065667092455023734199596793963912400606135487432433046696926695785886505464288089310953993962354327672220555684107215786626393889899999773507062996321977029974443951570533537484759701420144204486909042165080506632607360598800886383908282253246879810239884934819144990955072663506176934600234152271570002036702249799350532485904903348214334466854540512185923486679830295907558161772762451937241734360085545815730390705680313419455465941830252623414729733875389186866568342467708282082408327525788392423351813156772804605025410018518924415135623197898970770980749498054831819549875812630763494921372476036681397899841154781923099797154072373226205061242046676703753854761859585780936740395227653063267097521026693521976297366396411709395509358138851768094825620604763554550703814693690200762771795128866488344675718431151042292801635742320039691582266288322973062379731428913797521988622429405271717705488385687837665202317731973076144257842772900901265111369627490662084132689784268684225542754508386865428126575447094736411471171595844198752303852927835875326954532052312644985305548949015010173524190436424646426120646070669958092576107818366833392681659758927064753396622517279587810431583057219758687769470754461255448702857217597774487896524640906411734914814762094202390181623705081403342281600886731746973163083146614688936885097854273385986805018381430779795229373250719669252921953117198139465959293316699473889793083178938802114664002680084127110159563512591141466204185467892874919209564336038824148783192730573914577005415362185620890608116131116188843534105969339308744443041477157166086515943751865701344956120745514985314087302303761824395022194618075311076253366642069828259952133498639618563738515619055817253615412690151214635597230264891596291992899686024974821434548114874703882567568367901798667508314541433570027615550269761962946526916861772264303590047625927171871355797275800934651030747226445938529737832676922026966965525639236781408825763403171044202651120245534322862936832527390599306640821213701094837395893675957867068359038546433205427611569849505455801907911303037149579233602921721493604661956446144169941219308281520249998201342638132023965699419065592524768931610701422656913715665723151079001875417471364389169655027952657212713053331341932015493743728938533781738738236713376111387712223914028534230234693792)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [398259111376223776957377356540955681173711392640119216253108852282,4480842665567664460295587455649072649957,11374746785424779349839894521833353009705359086,2971915265852665843614424728960714014170644333431149423267089696773561757096220424,29856905399157844589162622336112393,13364845814587690340936718302864637510997961252926511748879,32453885830526723620927572768200486,578199712603116866558250497722914640,265862232723678548598811133839222773588,32454083905769155516305810110486359,70581019603987148333339675498332,4736724327786591513478630894235364530013,766340221607835540268095582829179877995803059702044511,285804709538513829893120804917376128864,1930200439218148176947663057878720711642050275966563576406246348557456855489920117626621874938136598376,367550121552175152984178522314863155052,6277859095411165738428906736566172373154893040637814347630,1057562725047092685658707030696310500318311947924072587287045306759494148921672290084148050407855531409460823168883,2432231875926923124,1643334008289754129684718736984521586980675120837334949,93547211823567016050057733042921903520351226271657,3644650234838350151290476468138,4736722380605930410362078749169836005292,265863855385806542224169224209858533294,334986226591504511008185324701949401008,38803229741518044597930287319514127942457265,32453915510862602248077800548439987,29856974723800044570458016686970804,90988691901198763840966729332229237421823895902133,29856974723800339790471362243762103,34401264523347696187571032771794872,11419337386788289903666587921644752634421614522,766338759793916995195297696270913834044454679795046331,24015403004544226639020414756755388,11107018054345552216776988637405097132108650429,4736724327756878534389499069343697639358,40242836246230734317731287641003967,90989004122527888791344183013264885447252287526849,4736722380437556057614031569266182363074,572760915008339202055508137424525256,8690642723121028804251790612228292981347444315577143504088296455221389395290579013618983823199501274424091550987425737,294861819739838949280120990842162060450134333386,19781855449006860059432153504003561912835917044115150795,8424813521786187682050578380,2967431071953203042390838193906554774591437,2945653000470262980729182219030921609058254,3049098840014228273622048099690179145340879,2983764625565408088637080175063279648741328,294861819739838462502290503202071885714492856273,1071090330323869965051350438933574218339882793980763352178170452832218658905883351581884123084162490796550125623250,8663553843824311621937507627973671112531618603775953469677389456486311732434040447839115889410253722271623073383946195,307796251955655624610592909365736883765180733396,37572784663285785039942471425247932521977813,38312214258677607995443701296972292076443606,11419359170177415023324205472219245207333803992,181602997808425230620334098615538129746585768859613,170160738001195351681898745655690794975,29856974723800044570451415052883936,265862232476089331815933487424825726945,27585315107403574456169878897956834,4199373111055454801342875604964,25962742186043669578223115644082149,2308629782568803804638077651844287549642726,127005341597067236136233566926500565687312729812282266594997077868456306763917522596961054623087997287336613863,127812653109895741308320575881646900290473120688469501550552709139920503616300669249401701153782761529003841512,588838146411231291175429943692671550140872142609927925197250694220174558258053094802369840554654583313137184463789029389866991,2521466940747445184898128752362395045237568123541494,1311151127527080117860891938087801555586983393466521591,356253467677401254324134727081488979960,25962752021862809779258375456331769,4912451969686127701002370324474,24015393121575798863379501210179579,4912455596463226243725028268028,160190554209719813444949550970515462141,29856974733472189069246165207652350,1176136169492773070303718566468123406112767]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 599768482754530484745908468991816144088587175331153106423983415681703674127092018094848306995157947979461423215130025370158057350293717940719921991866384255431679712613073476855304817966159926604111039304053861040296386665507221698076822348473939074207538446023105567765206022158479921281332694657142326929492396762569737282600782922183981947123078948890046964817439973510737328789623480930008989476630050003824406027381223110938482272028300164087877388664041556326169273578381529107950302826248084677604815335429741234759341267612805014783260582468816236875704795700556668846689948671380819846429723703010567795142277585369048608223365158375193880898244219716532209904869505634736527508311152555486825142628248404825511012220263975248441874685812146883190331571628605320217610418148436576804777283070354069886659572409400021799046283349672435267775433681792893518285907739332256483712752775817398828194542373676669457148175075042563130080108079554160541762917644358274204976990456059124766717059921157875932595244290781579932456144956598168561344284176558356726492578508315851512662715549674977962147489761830749434503353762336787340541192435218790022990805373698533886146407299271337387850385307100525321605340966690826554269010076739969812035758970788173033714013036235262082299908442566150948990085606682553657473733174388617143689854070101393300548873230874865323015288181378288109497131361782540150730789964926266960900144181745716091818199556335581774692495601276512598844224925852687585874028647744901702400979660588436333148996663835859515200377609632547192774772049892423483960841303078083168847777166209790150757478966019571741837883063293627615791033904341249448988277009388658615457369359555396994491532050506781149694363162833717626224872740976616359454378616271068681271990897741929363821993991360265641647543066000587589130633349260528994443763701898074604085813100322469728192451594756392952928083868106746862985321150233617464829935388903190752916414413682479770460958367269494787103186568597188180158709113629106998267200080536270692492505572196781874017672570156323699180607360724619164360462417124156673526319453909223995600306097982830041168169935306734908971344719006522091336256003513049693688958070891761321371214652560872949100234080122144213971639912069399027930449565073839685556521862800838593085698484929095787830068992891505708117063310365042447904335629034975013358715835510361755175474009421109691288364614521121931244208845538652876075486287381815915345452102084724807373345169315954312431670644264106991936800393060357174347225310463315750384240663254010394799451064013004911454973990523771604791404548498511033177154923644252836200011491026217825096713019409914303693216241513718920057743816250144866612606051591181116040787573587248170982232086705366727489787190232122852482318689469541283551409261857049215052953411949683893281769981177752475715344745010919934590308637663508953934638447518372472594803827517743852810977951680957271641009574494596043995624865858396913093253495032672141625889859419121483649286046241033257099188729489671634887202134556692)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [136262178447741791850429686239812065280,109478883081388660803792398728524253986101433422413512364103682,11107018054345552196965109353937325662500132868,40891873363220322565869724802783237,20771574463036098655009667813742598,1001911597385962712688042907164116481480712,1393962083348150193603015755314243566999561,1377628529735974857917716623284116271831050,22168329246234793880478366747381064582032955403,126764632968600557580,69017936546041208619382311557133,2858492186519260925880787717427088135919631,2967429076082324593615475382930757362554897,2814930727371564408624263551956179493165077,2891153977561854624440059464020895572531223,2923821084786264716932543426334345320831001,2880264941820384593609231476583078989764635,4199373110760162767775937894429,25962445012733067004950200473524254,4736722380605915902956699162668294379552,122303661810090528225743513374509209634,1393946130583751827018605212656603495274532,691528879728139798983932195868521147045926,528804429274477479485396392291178540,24665952808803056385212735564969915102562195501,8497326630018140512409420278715211137329688193991324687326866132089706346526921472362425698209685364616841418135148597,1418091169582039409928548639903431852687848432649400615676254263,32453915541088109462127916481747000,8533844848983805534306932794,220661827315511249523337508222084192316,40323728127613983951363633636972605,71879657775652450860890700932141823215043612879680319633353515766797463425506220323651178106254041832463480812456095356992,8691662554417304413943954489118621887519962191704534132129068630161973938173503228267844406033601212209625187863337030,1071090330341788470469047798802599144353799059184848014998078926519153606221160942486305725177737820696857968482385,40891873363220322565889516012083282,1071090330323869965051350438933574218339882793980763352178268544522378492082236797552615262149137153161081133307991,5449914949593446020860059475489957825094785386363367036904869380949394331227827769250071308251335899941541976,40242836246231619959664596086069337,71879655312726707025409664745078319259185636877689614607516566138343240692082943882142763642092118345192730700293802661984,4391782442520873281484805473250570246242,36467540884518284819728462971776450137528420,41524357311828503497881665786438613883130658471508303560895097418179844200,12848960475441717924639210811975569468245895325683843962985,69691375926674459633988532279406,70296009878328202699463052392562650489874291914165587482355109527056030115484365088215958604983795119847910030874425530481,1774678531320612925153797207923338509793583025732191166147665681626048875559293788240941731424821385079680641656917909921751906752643,71879659007115891579734930148372286339994566527347189340400350310992002787362538661797924037819949040554082659403175139461,70971833087706938807600796861618150050915683268796215978734805055827948364928441086836346895669833483672832208226515785862,4671454717468771147471214629913951051942271489791169856222576932949821195161156476538216576977268845720285144897969802926692079753,126767874299082414223,313898260708782545712212296736509606110430075025,1060869473037234961456517408719274045574639198678850525401403342955345356250608709638612833754433449754164237277330,104664517453341606433042784339663149224098150566648382679521427,69691375927707477293315879180440,309096015041242321256354727326029941782747120235611689804204068484358613580251651708161694140299279805266779963496604,227087666183004262894461777586830201330130658702444970047771580601953671026846,1071212344503995058148310361843148291868144544892218095509616158803808816133589519816977625290857319275728388331679,244591987919657471765626453490220308641,757360024707943928823278892629119634283884024691038382,2432104332041427119,4762839094584240812177581866155680257317572826383158193635745438276430157000106167381987475997268302762258156185916142991658031280,4762839094513631184859072229520804564165890301544061777735459938866050389577512112580865754304712872787875790948214324430001772721,71879655310321542530880294953701683572847458182152040194879163508776636480263605924350925706728001715310709050477295802548,2432033963297249462,3049084216640055236460821452539610069571784,40242687682545539761317280946231497,71879655312726560228059225447159824719345409764751436605334444214590406587558719288500046113852670042407109634335854139597,745384844908838507618057089486756044506302605077616887,2221512845718262144489037520402789209741560,2967430407258055697222784023499687776327929,9635038172238062894062288987299927787488155924,74910166583908913504781512540619493374035237804316,71879655309419665438315829622770205889526658507068948985883148281136093873532913715707160805449450779875405640366542657907,71879662700903629101798949002567368329499098047756580391180552069967902717397532363858827795499398652142082739741434943862,588838136294765899270725833607252503697196223365928968722054923596038939196792234427745352708406285884206421165869357280106912,588838136321857183842063555065745963514943152933401785020364808065698412898262472344137220236890579692652443141563463355177413,39516379577517052999830451128323223552144928618100194838267326482056427149505979673530697812736112894241701760468279084091518847392225,71879655309419665438321024610260315392724148360098751145590393792592704252849753070619229343132961905225130053170884614652,71879800607924912790877845443662186235643656293735175070592746547976066865953458049106801571857009877793186012616061983231]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 74310350274180354823765542532641015823208227342415858634350503237853303383672238703737279909676563672998702574903469097147790110534270760182781780425801714450488499118452172200991081181464628879606611800241325734468738674332810668550601713009429104957469012723158619496847779879865328850959017220344506127353500816173438118427817654657633508972066128162872036549024802181576222413621541802576988402165099035187900862116396657460374637556812760726145611128775822466168242530473908574161726862356286561392392104976935241521616418378558477813512897558528332667218810679455945777356687412463595766117373436290368941380312171687008647415351816268430988377603944492866355786896843438281784789746741445261573710812026083315547409406658479747273533440249789572547069432559983134934541083970115865325469517151821781540698793109032197399177284707818316506044122104447305767414732804774504777082333262762486189388487429189355976537743412836925644189373504804156330276635012356217501347593779917727557260926049210546789169217799321495047660629609166709939368380768631538406482238683906775197938904731425428076834152251690930200629758571523883193222634747146187715003012222212606339757263219474898002924884825702912050140945299513923107835566839662223065809452216654737421001622306379368852094457765674883723386138646832779560640221548286941575005786112096759603060609926865179604608922344043520567756394513802980963833344175209679717993466915707736905261663721733870243747306175309248591611958957105297296046682392438712756690586031615261567171678684672884643003904495335500278094261177725379061829276699997376128819309545061304976452923485077198223670833560475640644757989162120155714210906560400901517166304983601626062337408702361872977268255863231336607732401512171134236894052569063840781913292440133443121883776332885022041005899496404317032113692073717620383811590066595381780406461659584441649703935159561657777110561068049126465772777088130848239523311711822286366344827981010111786435864574606974570834600001310585224125434773396071999048080420728794088994573747824262287833627307809199382627365459335472848097073631050978197882342027739355029560330260156393403584127385661651304341206744206817676214859304513204769730355674875119083667249426796526860481963320855174288102178899592630984511471220962839152812578726853111924790257568310063515097790224401122461355211860219264288697659399270874370108205873906103197670521087243528723099314758035868926103593215348965801068158442855392259438551087078922048752217865733541757921211575944036479378764247489986046263613101595441632307169023999131162236171457869230835679741578808112815920610242388935732071731803948308949760969038583494009824465887002399476162891835113208262485095449231291935569177413567953282485132167908054448741724268093465745538087315017361599327164145101013395573772480441635125849985797132236938889066882400138895233500320828984861394953309480723426402684100397167304515066939673511534291971531190037252068864099797734166313378059689574492318028850495474494039266545842960092793266264356822019428880635130)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [329669233399483757972621903179025914495,2967430405716394486055687212578685037156993,281815159173340778526134768151724006018,32535322501045829548710212323908228,136260555765832144891215490702471568005,9144301998477233014609364077439847851946154630,8832080672674216534359837585255741230600624776,71879655311524106425679022834561896071671373540007178344752677480149993012860372951330069172641723103717980662548494654104,528804498601537826326081732354349722,1071090330323869965051350438933574218339882793980763352178170452826738027765892465638620304961476429472840378587803,2967432401262328468137103725624361966475932,8207183557138646914501286557,2472506591164683164654126553410762443638145026202270,8579824580436797486476367802646227127246823811509744156547844124435143694340707608053950682787170211465137279012543135,3010979238090566973903397581733790868413088,2967423095124686850580085631982524537346721,2945645023641746788918429657106891371813538,8262797686615782008771680931,4511943144457314226980725452114359327397,302790409734931430141276976294337488885588794022,24309168112203766376270893918418161478978869927,80553703991697422128367353965500521416641949215252187879414440,2967432401262328458466435182585465026747053,27585275498158020602459598824315566,30506001939687760614737651921853104,40242836246231324685605836648913589,2432104338483878582,27720702815779031587823406534824103936484897265742599604822751007052241592,1393956765137964080239562842712780328278713,766338759793895206486339500570418319042212948079286979,8774372888293900033012936417456443261368349408011431825972414095050235816841134958352515507114223803389576543933143978,11419293827322253994448755798314190787165002697,40242836246231619887554211526122443,1071090330323869965051350438933574218339882793980763352178170452822718586041908673114594651479173400768584446221264,40891863462119040783928672781081554,196734181878692968323995854476166863827,168648814659111443742285137351530860902513355078586855431130,588838136321855981388261174863133284095904121580306653016194150751536307096126433103109308051747907281280006549020758214024160,281815159004983351772832042964121525217,581401256672967488459196105405539828973098529851380862848928451301703986226295402654404547878089255544394134526564780004711394,2706087566719680980634855198963308071853027,372202663164069242732033835730715384804,71879655311524106425679022834480410653789269206735087140293384440788273610134228267641366590799256155234108058383503432679,329669314529127012267150881179784616936,2221506862569480368939064305894112898063337,37402242627995752240310202109301825532782486569835515965288218223014606349823594612626209387775090038729735156118777762314691329235951,69610099755814238225431952737473037982054921116044718081719915553867572416246624640971286959413765849980520466259172760569,581401256647107216206575686200043050234059233403765445640483513701505016477431424600950459382051541310940201992644210731359231]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 44475344391656425555686618821735573253963926920166098356465432271116596123980397833564434269744819980448121409034382957655626750998916259659711928414923413243248074973938093802255016482349728404576922784048887576144855423981502094965460920514748756344814168116009490208128118264410196251328937832525459962896714128471101102132813490332265800000703611684159038505131357557738658335711876352418182977690082358409082785538624363853523399214911918036608884316587265313490282132504429823505578987973868595101697853438615198026482509641644772630616395474182116034685910744982461882232195608363281527594580764937962047030766010370723359088878490826574295722542703008299060179597300914243671849912707650206958020176987669022073407806398813252396348832019370076017012354328662259676820881721556449133560488397933843620561263006329000847296348901981375931880912262599639079073467662449572785347518967686494416088271624927813750503920743048897568997259547736935853416152588901551238059769937534872435250052463490317392302370125310356879163032047782239719201536945167530060471484641356720777954561555083614644987846823067565342330886537154354451603907885231835658437043830041899192877847524321168068858591737118389821014028839281267505462480251587476200666236440404430131223767480637029965807957579789297230335695836346657520895829483851861330453754710867149531684501954158004063901760357384507023139641190446937334737518865912003143781540147732087819619258833641201732790489234620288526073633273712143374838534308701227078020597859446222811103891485779218077443626519419177197147898537713043470146289804815397067622357089644291551958117182638020946224509618400729895059531691896421782106115307362172429996534272926534230444139163495506554362779124535936831753446864461949443707945118486851224914970071575330271375266577919542851952545379810614064633553725379971602129774028204780270384440234329860580342571998272759213255868709360972272687906508343868023302357225127450584947571309741823744846840814000211819414372774670332749128603967251733142312487526700232664818831605321540002566720973566357150816314878774074869477690831392842412016841531577563455474615098438834052839688952476888476434585941782296635123575671290680968552414699075156609302469052479380366166228387599901296045797289107221374819538151784372135068616394215723820485104665886754112350202971219472246337767276391949125038545638568508869467350522555183072253404348666170913616532734793962542705702781154593503306919646582795187368839661629944629105854263650753411037905423244036675085176848907244357160700584231894147028869565292320902181124299859485786303598600022303078059900479437126332261238058343281447191459184340403491412023024000398730106618922633168048289075175400027998414341026193867459040824429018069228777131375893483116499317191048387536335141306165251026262150637118601613300746415277014715159106579293163507254514761528600611965627943757236407359560212385396724988234159001263883833784552858295992344)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [8497326629963096545625658562436551435842438107412207127586827385120004214381635323336302062816004919342198401657838595,69610103450203569577107657438604014184821973545368379612326528610637721018665843130441863781320511274483850035607644511244,69610107143991307067814702422034911041956925368450839790292194566566981243102767639932006245269366813751216402223989890062,1037271317134167058792194648734930595195610120533716690379251389784789872552764037802167332983331008920296855018511,24309206231140994731761874490338382261711117329,11247091950312511912858591942907414856668004904467965088403503619093,1037271317134167058792194648734930595195610120533716690379251389784789872552764037802167332983331008920296855018518,1037271317167763229924861711893292229404136784705541372837771132808289709067220915869869747164044171319370961755159,93547390332982419612670688378171710177963742698522,249905005610832218566351839765571836955,10878490091313312329292109679357254227367230671584539046881759435805,8497326630330056324184070004294282779090772017939657525853752781765785010265073524510294456603514675009625794990414883,93025901571103624495626271106761379348018196527081308598386325940182056,24309189896257343234546566308636460586505182249,659897751101486418904954320232726019082544784859472501395480747056,28272963882778205114637059206242097507114417593229452390200580731978226743,2967432401262328468136070707956234231585849,212686864563100137416446630164515626043,24309140885626566414948165253271219629915741244,2314063666371975631001102199115553851579453,8774372437392076608854361590377476359862617984295311198779339637539339793350299446940144600870467023693853110508297279,19784816082915678333209055909567060613304601622733757508,4753999269073784558470430497861,38803245693227757678422257218138090881064006,3005544026357473582090368649492814261754953,69691372300930018442830211554378,8747283107138433801686965164929568829166746613936672703153549768048968807753008954326453708157940858605992841303923787,2532120709827301112722292895320767567073364854950323716258803594265829314608400790221880348719174514119208550978470124620,23417018484317302098922030930371318319526550605,1071090330323869965051374887344726070736144778331765739300700990838218622657325601527994215737468342868792601320526,8774372437373674865505148476057351848697698277395284647875820817860339490716325694638031035822849013081427808782228559,8589247504806682855256202320,8747283257500203065996053466134986725171566452559473393026261181100611453306780657149717673768513289579533565742390353,2542211320508136983410407042959913149677956650174537198627408967524819540391653474118210128877633914946890700888165424210,69691377136633296910143003401299,38313243082525698025324901408893797280095316,38313243082525767351176027209803820805758037,8774371986013142753700662795743839996640319848290413390920617381954350423649953595605724637305426674622773574095707222,8774372888293882115054998995022758801830104860457206852808436217853956616928327248017546065826660756369630371076217943,2562386379444690082239590019175224661584659013765393463072048951760538666103265791528758622903967462924828452064589880408,316485093675216655239190298851758992674174283224661522027564203929199392514238598272299897777737858752880674858966105,306364296969128550743317398385847447024516101565634565732465876899563960984746678337743853437714779510232279593721028003736841211164597338,68034393827318213474922277246018006190590133186008651760526444753047337276397742718407245517374500550534601220612868381787,8774372287066949567979821891130593654180128525351601517743349092593717312654948087303090654146113116456230814738390109,44948355254933632840597505428593758,40242836246230733957379544970730593,570911791224741243513593725497482339,8262794439988825035890596964,38268756061113560965781591321292421461286989157460276456419731924400809064308803627970858753780845322623953382195791788139168703552614,581483918932270104819259588799458493792998579452851461765235713506334483895980833546286313442362681888511454217181103051086955,11419293827322253826093745420911149172354456684,24309206231140994810961018652428933074285665389,2562386379444304769987145274965970084017641594678998758760295492363219829571306584372667561999491292418813921049073261678,309094812348911600032362415400479355924103581702422496297741057111179573684560570875660239206298291386815495536745584,309096766629912775666749368238480615857845967033144900207806915039581071135521380047319888323967177349317365600459900,19784814986610995366800367189981639901214132959315074339,40242836246230734317731287372569892,2532114553263832926084915976720751919633707811241062746471035821607472821848193217502953022859320827180317589352141135144,309096014802713980234975094814544912064661598051887542293827418752956212313828894630167818193608406916648639452519772,37731447119471921415402233253728626961018261480943302296970506145784209724402503662912265566453588826003100245392,4533362769822434281312650753638317376192464945733287776036594066325261149389370994324471666452068791343919828666784489757963558318,2532114553263832926084915976720751919633707811241062665587901195086918686996542080919362524134828068850847624965434482098,1366739494156714568176658648954740709039546,10036429809069845973891162038985918480152010176,553389009988090122230548187699989914087486225780187340399683195856410817670371069908016025873521195545812883668319490531237357,20743082420337319330487632775389066321244818949562941281360010189561247527195685193053887792682009099039401252801338415357428,2532120712232245458262010824609633205107474161935523022492477203217028766558427889225743062837252776557905144307960094201,774433763484872457967650900832088554849271784541986038235044296348988873240831722826231797609120618107307846165546411182183620080152531089595903]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1629297798031762287645232748665618626321447342245045003673355875105943114729211387577016796183499623705156313832777497608244625723297134635298698117788518711540799296945335922288387983835271565193118005751584558551059908062749641664875949225652012189912338312861457233931393696339606281792942763870117447583497302355766009255981963097063898250844113702926510063550249504917201124039939314501531204307591016048234712905843286299348888432181653840661010146067529884221979903972674319955182993589879530520069175811907403855875296666663306322492793799476397286919528112240863514782662961263603247334246788343231987293649752037110163531026142526728990588551257316450377734819653696348218024492147566343128398695326242979469074009977391931837734455480018857124522901225807416486331642836898716920204108763183132464920094717084740606960393255762080288013820961658440389067586299141311052045859777296630529312824140523232595845041022029053776925878792979266519333215089130073608826420540801407687900924399526633136134975720019454628563873270081127828453521703222765780985750906240651163698642874073454818282485331205869640035929947312431748456861446688356102032448640558923333726987138208017617747837141857602542959297619347778280375921887459238392728401890566078756380017665451939127523339448917911499572793196676129597462318186975119916050154093183818232596384327555782752679508760488947459490246893628119461864938369363461552419262055377913724726374446721942243911691018124333959206848474994659481003074533824220689875201464917944552856230894541426197586043914369844380397997367004849193151498739729221436656030427201692225063875056509070490814800064566878511872315561282734470518019914956394602455512211411629479070557841109402278149347686907016335687040276540813557823727836326351525136042872882074379679396654004431453111622065361765446452639206893266168020278873946038442074674981353056365036677308843984789675575902746281019725839410388390179699996611523280159528596488446229387405981220223882127953400922610624439074218059440026397939584492062960151936944943347530331661831970775167316833535235308117917156259177026246459822025858487116523265442303506405812598457845267784012970757314191075648472008201801761079141094851507249361130184016068229515370025216714933750216900245815266068688701684483339435056117252817479756988135913540621184060238908560296236454011431139505309973024279307915848839008159472038449989818816020852377129048706714987575882123812039372560843120462349396066405953800401052924996032166985551240425454973879633686188445136425821492926860575474929102836774050813125116474609108308669413105821260581325506098037626876103316065959443554749601901276751068345448302947854728458947928063865019533951534419209159665042981455315555229393707506972979732733984872984224263527979165464349113441241870494897092838206340581348451035951940619361681315115556544725620406079659299328297152995304497746390146152198325033060227689212352172111584431886976279371319156801896772652862630738923438769473442095417314904633059728076908814161)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3644650234838800511252675731201,4605889540951162282153592926480545283327424497185461706173157488142199002492295918592741433686863474432515844,1037271317134167058792194648734930595195610120533716690379251389784789872552764037802167332983331008920296855019269,281815159173340778526170805745641299718,265862476152238097264488883459977355021,1071090330355226938922114624065943798037209724853577887981486823728553540826943693713386690850023085656487611178883,1071090330323869965051350438933574218339882793980763352178170452825641901537894288449967541336939217208098429181849,1071090330323869965051350438933574218339882793980763352178170452822718586041908673276853928308386764160162456510402,588841021181603380116633271571437256618935361227705098356226074841222669571879718481490977284417904723532681511162930780020684,32453885830527166613062892896100314,1071090330323869965051350438933574218339882793980763352178611823523532451186509067286696931406267750724450260197342,8774417228814563260329604470644304893260820788839256498169260015982649566355921815761086219002324366427438341064597474,1071090330323869965051350438933574218339882793980763352178170452822718586041908673276853928308386764160162456510437,588838166585058463729403305847933948790419087282249510678844345944520151856812758240464173225379944737284445748954441200017407]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 52252734171221455517131659083405362785969396853525521379047622831310580642168740197693202021226274168891117557126482643986267560500363273949206406600540087557453488627614851509849392340088652401541547562237889089548248199779724843009709701934240305971106515028055198876497319378488849353005381968594059240587983114185268197656951195807721534409444158186318260341976756865583434567585865951019015419478001274444058672985463616612906220335770701859502267970560668181843148945916431071633423257581543672346229900991823458964813503767508185641890800523550814776362987299985870322026449911163424301098966956314499963486213816771563409535220024554155439677374683371760704186643787643961770471564645687284067895388320147575593457623498859417132918834771212511090110534581726887348337496161813334125758922832005753626250475667679856649281055514178854238872412608818348139776831497478869598227967357949177541255408728100932441473861441774486965808571745260707167933716733689539298499232596251033290052677726640725123985925498442824012541348569588960789860503527564115616377230964782324133193241450053363685491958931790075757837005497828742152997701184724479144149205472379754283924156573732748068713604649235733684299025095762832903858819999396412498404198114104486523800588730311660477722746217205741216125341840220849880236299647027332543890572297453926969515247787686909527104111736853580081456545498481444342359224957647814542139108705485346873118866955345422752860436955942241173443788087276200929091450988084174922070694071151757082074242508941999296723069233709153178376709205727060545088556461133942360199441727379880633735793267563005317068874885536486084702347245951015122337653321537777622483706191316527167197707547256275807379269429298920530898549955788121897704853586519683587609694654671122657738478607586799841800992245028576521315370057470422883649570356301931596598282049437499130333188543900272018127132814473689781520028793757129392873522958808774191003674997578696339676496826895966792659830058375549179858008906873394443829556617945416372665861411627569853693578289258800837197948628379241994146739667074912046893702747384829296927058832666317664870376340516983307539631758363240848060374690264548418031124429373524113372127206082874449453039940350555379933051564440195664456644698666351993476974603760204505810569233513827484215245123529722994285563983228046077743289691217013018592017511476861691993437358335678695362262380784185884160586606598010276311300640128078518512962572978947515893254158859983028780989847504513614538183241739037805955077579829091922264080342641368337280926796615614887096684341099365987508515508839355574329728461305456283017061983089934336546838897839169144376023915812263425463372789832859921653559117972871831360321068893985454037641412526715258673121464709053)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [6917754063827091788290984848483293467204586979431066956096926238157024971924458046414883182241816339336503412,265863855356060922284977303181934698615,169926009055267282424221832586818212834267060516403730694887822005702526056567343956143868191475832275205382364303475959671136380,4722653366777495269352516043917138960512,169926009055267282424221832586818212834267060516403739742249127019572748246452137151873423732395078587969215990485335312489881731,2532094851959754264715639242333445144210264988488014567166809854139803940389368771954918843331001132872345786498712445060,285803329829580036330057194135986020487,8497327081323677926893024589673341575295651067549851026895328199540737062144459684828638041265807460594431507451453577,38268557045338848717785620600671616131616394185211325628810684668972228752787646282528720504854309143281904355191521161325980372017299,4671454717317448969626916112228445812138981784838566501667226458008109221660516839142302754283445686006840848900221125013530583188,78929162243982092404671444260103880219361662476439,1037271317149845271987439278208832691159589230480568208859893936529089796259510580900428459600997151373198104830104,38272921157946459774314138153122881394509061410257034459702964292522998562715286523447484138226752587436203419496996228697921668882633,6269190640867933204364038841125571109673117282702277893121091646513423064267997498734017621229773193965585989547953474199358069648357725694366687438,309093609858368440517045805948906877955354612852567817123933151119932616196417965284962687378192773138555654180544738,35992595757111860545969723150583431975510243,20742921027254306936552760246060425611432068744284025155922930505752795889009037030984709972012648488533221040708899192283374,8581055893497394592510162964507087958426566463889396600023142905249807169029505097059549772395145120746339879469818106,4717352494528613111803374776267214163975144482749286035257908503330636215362841358139752867777622685459051251101793674126671585537,13266041754914793796600785686603647370104338816873772818704,8581055893350610681086798387763995421127232899678416440716372717171172252474968163121467269439088430148684196029243666,70296009876374178529815910443028565126423735316436519225505247297044083229885932551008251854006083650833817583984301941013,70971833088608760806912062488360313753859019602132610823597173021465076985483168249481206567660268259376007900780736651542,20742921027254306936550516673195582621370490785693815334230506325113077699287659788638304951371183256118998046721142167806233,45039037815525690151710857473461016475196661246294456988150253404095778776236885184579771133937172367538368520026178929664285,2532094851959754264715639242333445144210264988488014675031279895110677690357238847150719228723868647891739974980587331873,4991675296497185677257281937698,165508439986258137365685751192094548261,169926009055267282424221832586818212834267060516433387040222433206365283543850282099789427449873981346942029284892645383584457000,20742991638115042837652323672949594066573289162555180890511231329180637365898401037056734128646011348674606612641435137188137,24487481494388655293244004583886512835168149804,85173503734404319591270983127033513361586549203480103289004337,45284876073451485238292878423460742073681996092488507319837242768218712549352906722924804699723215284924243419353059426410805,20742921027254306936550516673195582621370490785697434941433402491011387151343430445773136897559935919212535711863019977941305,1037271317134167058792194648734930595195610120533716690379251389784789872552764037802167332983331008920296855019834,309093609858368440517045805948906877955354612852540840718604718487001940420436714521481187644763739018499570488418621,38268557723169042105226041849934765188526572775879140723036848471020198985084618965875053330195663088748403639552769525468518680731975,169926009055267282424221832586818212834267060516403732504139216343704593270885420910374569536455695086585831792811078598965436744,169926009055267282424221832586818212834267060516440797733933648409401278432207573902440150253301552167271679605210330696853332297,20742921027254306936550516673195582621370490785698339567130572314797248442081376073352920379458375539905844553121720361394506,169926009055267282424221832586818212834267060516403727076385033334634905299936717099909909994522362560366267473397862090961690955,169926009055267282424221832586818212834267060516440797733933621442872392086890838125892036728892582343040554570269151823881412940,169926009055267282424221832586818212834267060516440797733933648409401077466815456961527000478752658000115920573375952380886098253,20742921027254306936550516673195582621370490785693816217856266293310694529293130079894893768870416973057661274766887075553614,20742921027254306936550516673195582621370490785693814229897159428966699462964394940949993691742706476208443531600704330375503,20742921027254306936550516673195582621370490785698339567238425267912741169205084186781214727807195940780367143549950853488977,20742921027254306936550516673195582621370490785698339567238425265502309570911304376729121166793371349148364477724353456349522,309093609858368440517045805948906877955354612852608257040318168298550491098702738410250647514473274028948134459187539,2532094851959754264715639242333445144210264988488566841674286434701725623080572833056773304478180351471086981260087763284,309093609858368440517045805948906877955354612852608257040318168298549029507846089836284239093953854690024700403360085,169926009055267282424221832586818212834267060516403737931893399339611249045952418179486400598382699781374681762550415525876441430,20742921027254306936550516673195582621370490785693815334230506327925513560785357922054224587749047169509431793919708436210007,2532094851959754264715639242333445144210264988488014445847049851667640819922649679216153728652806476532608152348752191832,2532094851959754264715639242333445144210264988488014675006596522448079074592277918883014454568534068127474241729439310169,2532094851959754264715639242333445144210264988488566841703908932408719428749892338016908986035925559237891297077874499930,8664785156664732860836255924719893137762360909839135674192533028733829327793936669608805088186775566483053963949220187,169926009055267282424221832586818212834267060516403735218016307838366409789808945858015268709834608276789915155615351268777763165,20742921027254306936550516673195582621370490785698339567238417038782991987002184793018212924932791028749685928953209400959326,1067908091873943698161246605736002994004191170526063396221522919612548718798317335400051917281317348758606395318623,2447661063330045853940050853449832651721378859164000,547204605563700181110692641332109665,65470150287852945540123461788002,7991968493083681950412153187,24309178991265429505331059119978712312279048548,2496984468543708416463057275168966122062011040899429,2513061254163290730930775506758349950774102429114726,309093609858368440517045805948906877955354612852540853882641177056650277660190174980285227506650664087138477277290855,20742921027254306936550516673195582621370490785693815886464582114439376896716776378296760025169980099118183434700939170259304,5578372307873270870118460581091917854799859031374986349440726835748679700857113334701235537903263488408668348211297100138,5497676999183054976691713106966823733727055725349073114664768730856784462669087047369059120613259181176296374087148740972,5457329344837947029978339369904276673190654072336116497276789678410836843575073903702970911968257027560110387025074561390,5497680695827042265235549921736290650947230641128135508790831596700775434235559530990516960099623258178578706346295796080,5527941436585873225270580224533200946349531880887852971831815886035236148556069388740083116583374873390718196642851430772,8153984328254087623691051381,309093609858368440517045805948906877955354612852594777066984592978651696000302580020947420521742584403784148598235510,309093609858368440517045805948906877955354612852608263626353840875505128961174738982181816968420145402279237469184375,564792225457109786724319574567703161342139140268984472795646257037929069720962966337723346499967486806753812692839550605697404,2513061521772233113298253205187854666269978559357309,27720473631545974473822672578972837752307346268976761387353304317567279486,8664785307026502125145344225925311033767180748461936364065244441785471973347708372432069053797347997456594688387686783,8664786058560159969745847914744234375934726835611224829263205026823398203251350631004550137805262084743636936978178432,5457333041481934318522176184673743590410828988115178891402852544254827815141546387324428751454621104562392719284221616513,8664786058560177887703785337177918835472971383165449802427182904019677403164158341339519579092825131763583109835104642,309093609858368440517045805948906877955354612852540824262755038734667023523208830829442261987523595790334712206172547,35992595757111860545969723150583431975510404,13364121469896076758275439297915552300036975423701518229893,20742921027254306936550516673195582621370490785693814671662857030808424439519342325638585257245004722863946098182168036614534,20742921027254306936550516673195582621370490785698339567130560795260422371834620850090829987005735154272031605783904374595975,45036969995777878092259560643937220245100580469226625954585402222069365127145405531570740211391742206787982158070787235488137,557336846411164883379790216945733385905023295325434338280646479846046067264407577255102886485531416797753353641748957075972491,4565178071326978282870688001864131053358637338780689196092793109486290243716453011504145366100025375826707296827109457152484417934,20742921027254306936550516673195582621370490785698339567130572315600717464205390267762586730024428611941456242728830131872143,2223851021272392955812814223518282753583173556339832589220292560128975159322175639590726148145135355018825201014483739514030939808145,2532094851959754264715639242333445144210264988488014675023052372373153419802240949690241669364682462810757527901676085650,2532094851959754264715639242333445144210264988488014675006596925016324589734519394408424036686177755775493788533365252499,2532094851959754264715639242333445144210264988488014445847050254235910281769218821585878078146434220477904761607394795924,2532094851959754264715639242333445144210264988488566868667143997301558091832527666469866335444529635941748858098387362198,309093609858368440517045805948906877955354612852594777070600301759718879264869008414357687814634861833273534060798359,2532094851959754264715639242333445144210264988488235557879262382745155964808651349890309623072970267573403847023751438744,570245937188548575606727907071584703499323043006827319097678126643362888996375425381459722802743431245149644265410129494647193,309093609858368440517045805948906877955354612852608257040318168298549029507856982195258086609667663979920335206195610,4671454717317448969626916112228445812138981784838566501667226458008109221660516839142302754283445686006840848900221125013530583451,2532094851959754264715639242333445144210264988488014445847049851667640819922649679217483281196855611775087869162632094108,20742921027254306936550516673195582621370490785698339788121273245780208016033189645980338533808541711017241594527650668454301,2415138548170292172821637283915465204424490614890910,33137962547702901688634509584595293132602013381363948584799912015789986194291770605911076688112871087907054088955405220815264,309093609858368440517045805948906877955354612852608257040318168298550491098702738410250647514473274028948134459187617,309093609858368440517045805948906877955354612852608257040318168298549029507846089836284229190433540406982501210366370,66684894812487017298968961009362444117583763476661624611803123726591747259335586599534387161490926426751418408443358323107,169926009055267282424221832586818212834267060516403742455021885172275132656609342588852960893956119343621494602286272828592464292,37902564644805878588373942497334580249514149569626319185373432672520728000564023676644229878450697926363725024348638112099203484328357,70981923697786877996098055410429408825163624927970281802827943883327700737973653959006841026390135407722993433080252965286,20742921027254306936550516673195582621370490785698339567130562441568939113743235227265668261413081899323831890092110832050599,2464099522065012777211071006573433324895916664136104,449626692154145940484427337696843334882963749158611767016090919099509313216937,2945654329941647685725169444878920879808938,1392033866180749577619225252551214799538315759750683015043621784563567377092097885247517146955126862700731291547437723817220788822452,67572543208079392126663456864702654903572710540351546459078319859557941116260721501510131992563853281617943173026753388981,70296009876374178529815910443028565126423735316436519265943519784540166392106455784902525087503564396025300497285324579255,581550966646878087674486218729801404673586780856826829187711000359667365120877833336938178694116446936525043642975398385525178,4912437461100192498391180550587,359574915797112687895976038938664182204,69610099753409220528253022243933411417674865200173230466805341808692082906225366593133463970446630574400247278235623203261,69610099754611784423051750124712138498616676224756277412219562740703720036095988936423904854517885014323646286141830832574,570247682238144493302510945392219685410602204525570739395011659214898733520968353117215564603355540690752485557140461329686976,20742921027254306936550516673195582621370490785693815665527817531233591968101885489092037809645712648439897297701775442289089,69610099754611784423051750124793623916498780558028368616678855780065439438822133620112607436360351962807518890306822054338,169926009055267282424221832586818212834267060516403742455021885172275735454562307339219346202197497073673642460225847164038914500,13437687242533721318403664177738853269229781949537259987399,570245997723576787756414372190610195860082729498851497272170335190084396185404906952790396418061352388566733232884618459455945,38268722891969402093383490977121242782597966413265687592413996741806133352814101033167191914798302050869643987396727270539878046212571,570245937199629337665645993180534244369897768728048638046386783242066255047847832417016542982706027477223413144868750578786791,4671469095526885639168363999532227744199834138222924109873149893321811354230208923546058401730954120129614438131834397056663921131,69610099755814385022782392035310047104013043895710804879442744438258687118044704550925301905810747204282268928052130062828,20742921027254306936550516673195582621370490785695625689917741437330229457438226128175081443178118693077998803898063608979949,1037271317131926766569741918339807765145672965276483546039985468831388558726273148794707301978749636022901823087086,1676260544810931056515026775153643837512777406735622641,109478932124239123687034596447478268451062132796759971270664690,24264604741408547612135159996686886344465261047,143573257111492888054181585656402387451,8664553383749368043566423683937416893157053345058866569661170997721369863981484083448978248729120069273075305647546876,575864912907257270516251938349290005515663239712247965826649770453012424660645120680703613850532398799567810320994884112196093,2945653662649618954062046895543676377604606,33184052576258183756189673814499839]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 913422480990070481816647796255050554281739392259119246875179753501486698098486458148770831322586053204056187021304900526548155628692808577112921719323106427600511168034889100120586050893829255226353680760989527441050684614173677086994836774244975281213159483625225482669447659292196530464357325288660900946856906828537281921543179195756875027001132372856045836795492488660534909413427108853993425650139160058645236932657030460625307327832143173615134183000968119875935527074032105348347117892612497431403353933214429654298029589435232442481909133991549261405644922466561661878103304538610224202658885608017976209108224861473579385522201111925292757066466807456091178709318905791602686324728610130286744624091519158824988119074480648898296273658739781298403087352712135869222201956897631753125460477406356668478258163113018390667870258891305251573203030257570155744321152863362087542072932249191614696179078905567931331430726708824115193883308764626729606283437174533782029530255066171023850638623137980956168731456432978201227973040441232631137816342409642597606572483668815357168268205309677033691660224968099076551805438104814365357750498250532120303642870674499285980911420804729056945405426131626331521667350293972093985989178825056933250702091134658638303232352229535647292576159259767649102617550018785023692664553277028449720288190381851135677406245566265473732875315332027709054148168247307044954266893842827561498138879713217308308618802934147204603455781688632072281712366923555582240367076249259455640738007455925198139985525551297119552827495650327886757140937774763454645571378073545687950945373575156204406508385334122439767234534817627901401592350375949160672811044164139932241734667925998069533896053259973649787190693421252357841125727502356714407839956725222134534132621065633817737418083707286604066577625905597412218079124190473656383848445851755980967748415834130087815457794690983319109339399570079015958687949167590650854668571874507744752652208704322215647832488236801382479237560410713144975227167980504480831130788015473023135977567870694563636158415325290675102026539649128570446861598232240404154404361627962308695809991987278873571141885172635494438460755959719321577407705654595627448127072126610052048741859582730091595279165430183804296309348947509660225562837131824114909131903987017384269829556531063950642870510870975268095992456908183969861627739948156751577425692484767347022830828468778390239221259834034935327875730921867940468606661572212638043648337436161918946457496465375008729546200676189536479510556275302151864293252264066381448497984219788244015439605706285184820115321431803878151053595007190738356483622322077734431379333026759899411030179425164733365275742069285643304235217566904450126174824684977070175354407337491856371986092478162744490734202022855964534025487847393311417568564200479193115962014992322988848398479075435653193623858321293372651247712412498375100126195692355073850885581940152881744055156080364639800225577495297329565305461816589026115820266073912705244090438216912160629529203508868583469564608142619707775843857291875520325772467314867635847129208251961919637504930718283435871297191505611460651717643492314738745539202836596951929680204572746180067426489080195950914754344364506210110639036645737240887320931880066611427501688141787349984944928061894656729835051326938198395833239932803780028454483127318691646719957866199366394394)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [9635038185530829629741935356428173124322468355,11098627947611641054634993162186707535753307047577503048393732923908,4391782199221092138344946981743454429702,10397135264759581254715535362493081885453934664895159771656,368943023489578401916242355284864432380033748750857905773469185349097393928590871975326798903759125308466373450985132290652348948,2532094851959754309512721870684412600620185227776614635774132417403716493473508105844350111107748137769906153906369569301,20742921027254306936550516673195582621370490785693816217667525274478694962882354471254074005734430422070821710703713346232854,32453915507235824789238311336452632,156866754053535973918000015406222680606,673538884402576606139489497736643545711367927516832290,20742921027254306936550516673195582621370490785698339567238421975899290249131130954629123305392959348732259005275978634207784,4450268231035628436752714492395789591086,2568159617429996863390846787231117023669076093670174647211679103474557538377458560570456137052349140596960798199077196022945811726886863217205,37212228904644310105152611895270385142309430,37212198332400407052087534963524634992026171,20742921027254306936550516673195582621370490785695625690039072716467008497114754007151294668831674889285757135968412037653057,2967430407257976460597788751643712367207109,37970938956228087074861534895973062,89103281981955952607814892323037139424629537367428865296444192079323850,2532094851959754264715639242333445144210264988488566841703906321036275883619701003754218042593734908953626197612147352302,313496019321507975240478537486492999573266893448945718965308387699534399720731218006012110844988431654797096024477163485143090248936432435,6277859095411388713211790814114715858101360429574834201404,1132595977912097374916707778480371981853502,168673900303627269737627396222275640617433655501858079351690,169926009055267282424258559922194136608222134412723041512248527022669264422018328475814351500391111204415472548858179008711467950,8497326629944744071739325795039705212073352931544953209159560911558038115567847302015568779167497037945330230274139055,8498295657843093436748324743383022535350213530143915049639003905797899867416367280851774466928398272295599015200924670,1272184572121683017690071992604245908238305177253618687]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 16407571674780450723640159486925960962716150611602765493231422454201166898364612712587063245492519925474896864155409714979320747917496478361399596055569871798271486595057125756847405446174556701368510268115808607239461479951858514823390708689338487737367982456509782988165288398966090042689777021127468029034877721205280589129407513990339473920927382081343635388554375678176142308265728665744221459956943789963745418373326350357000896461995944758921356011281529147758204209847827973618094955960452351231679359025546419185691803760349286555738072268540444753587170693501587407885172444313393566949934644757165375286488301647676361548988938076301011594482197501380107806707653312692830782132265053182676274854952894782174617030630605913605147538600202672018966718375254554912695429622230808390768343733266873257070899238983708346977537582084393853997740203941400924054975678723420912972522737380712153435387990318034930995860665870644490540278322665094112174864549082668100766577579839594034971805042374062669998850595724920178149588759869822149457160996234236689520135173027197600400493354327127062834261485166605884307134024392091044180967197057855087145612052929677434601973541008056465704928173922929271523734601541681359546039407952428565943250360277505009080362376004008772246480991831142577166021095831620823241674495177761391504528083275395597119958545530981095087980050703081905146419752183118126585895704847529535238229535911566297775716166145177355829046301815830411661941006327564675754427193243158621994927250647510773372519820155338879977909505803155460965506018413803148318667025560894883997362934491623169890132733880422004068094839124974431672045744864233195488777808210625261911923888710348627983174506178068940101855622503753114570539315247176626744330408059939338136533459046063241747180623167040942541340754044566479717952973533244582428612293845651961530923576535245392586722100579155205553525027982703629638118434185931261891473864899974036756215208151619451980992055065649490389552538976779545138740775379959997368530066312234621428328739800870397485793658997674352450034141181098712353878348595501014167050876771872860708302706825471778490355363833939344853070814844016341630962809434650015353974721281133245182693929852514839435999163410465009711991538448274392245856881735340135170714865816670971571766133673296997544074901685747109238704437920689018855943414234576961414215993089632043744520848933965590105887892596107793140743632325536494945704401177843036350929420248228511272220969340974560101016146039047159057880613775484250191140539756800654868524117925950361534203518800518869519304979923001664139782239794960997545390520158758358636263214501054083330729324544014071091389692869772691638350991831735326695914890815214455564869660778525982875590055048316646183852591961965919349937027275446907254520785694217107188873778053642630167401776385995421499491635097)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [20742921027254306936550516673195582621370490785693816217788846680387164683212996639894719472061037030121920627923398084895770,93546855011643839560087468471429487092376485864478,2967419107278430314271948193896984103462291,1037271317131926766569741918339807765145672965276483546039985462835578091576243926864090275760198547884438565529057,8497327532225483433093661994318624017263137943711746680924424779855353885722487485906039506222001193270208768019375587,89162127075864260549386330313778622877701067875816,169926009055267282424221832586818212834267060516440797733933567521332749710219076480800917991031165674045609803321300397475341802,1412025003927111582903240074271782390893568430233520075184431021768767183287328148456930477641168301057008220931604735670753960182372733527578225735214591]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 3000543977703551508913198223715190730627158413477238645839216752675429578987291436330170561933620288100202253917591229918725262388611572344072459211742531365903084751130620710989434364585369779047109342128741250573321768120853784482639043124209197516560327195984878030688674641609485937711545398348183007936424813732460926666660783963064819963475120258529698990998223591547991089049286453525872258118324127764790209981848540033580157235433224124088660808051542659918272414878622830262494852103463825029641917942176456101649820124936181468337755797937590289928257452095653357421536360049637701036793672155984725046190428089376897559429719401622793425838361429036200213265320320407363669478980143998514616707324022631084643087216183306150859503412556918050522108230520774010827567667182119907720340554812839802511782030078343988163257721170141175594697800932377642925892672748899280114496668096285222054025326840734301820886442818529267268847520692233760319390807438029834231948421028147437042166760051187628541007298721189399547929235099301900351686411058850014985669940702117599959926894895177307100830114307503376643648529588189576605302282640499269161197904839443603592854503357447734192242279560203656025934797940997099295093075589062301805469282017006305437820497124997348344002994696423821586149810878364589104658745328538871203564883331719114813525157725051271101431834206097275352517063824960941120377747809334384727827615121566194299793537450394656556689057686164171402172603848798114202454127270273389313674570432916135105412225277026294030111953523017244866805576338958904657790092651375823296362864905644933734791934372918218617333978504310380761954846687567543824384490666468886447268944482578938032446936485702567710851116859615654884407935778667485848382238882228794858645233354785936302620409432091621731911829348220447096800586644629499336262116166065249025043767658862318224278506958807054092449222649797064966902301083220137370087931341995471662217991464037737638637384283815664885180217532035116785444549271912829490017575012561175258080115516416312434407795048870464173289159780244615587323516664006826627155765789651656790499428049784263037738194288784505804870517999861680405217424298797833837979221264590633613348082837460274953380194022352527178658533934905432922292736399111126763687118649061805720128393176149350230816505865648635875982954404571150633314590027606916389760966975426528248183971273826036132197638080261693613363143396599659025774686075511056169026845680819221774216059299324705674421954753023991324847813406891112880283312328536185081652278458644322071030765717093774429043749427440327715726626212950826247004555149112910984501976377559954826748410977836743110147366386414536696303131247214667503039923606116574129531002643870784550939603501552)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [171816903445855878489011670346003284687683320732487490384099243016753308908880489498013926191394375257408242892370224469081597562407735013118203504225,39022723202800695717520461956657923607098081056222190951431935231261043867220997706736048166881037135295431630799108121521638753806040,20742921027254306936550516673195582621370490785698339567130569023587168362646981891013479627963396567196461805338779021584143,8497327532225499111306857238948097919359101922821693532442905422402098185646194232449137767348618859412661669269186352,2432231875926927153,1037271427273614755385716702897154742148857497165634016893142268491753912447229303086581822087981740551576773306164,2356942552601637430543448851661189706542793442737333321981017587001705127420683765385545158108077138965880263007840395724563738109766,69610099752507343435688556913006007806246011266659605097791071971067680723574881935917277083163903347830768691409009616724,2532094851959754264715639242333445144210264988488235557866096337515909368462573590402944503526893676190192777198548658010,90988825716566302899356279462981420495062837602149,570245937172540157553650336787985752615492595404829355631052338781458067974069350792560103062217679628558150069902046566393817,4671455130719520318161268044426410226522549210673712280656081993686731621795147691835001959312141296613131611935947221333432182764,172346259247161669080314004251134150729733216783084250899257548968812661408830785235593673212441662406921735701329869623350919411421375234163360245744,1412019340422838313866719107974551546589151267578065463677313252295933074449727258328236198281751938132198357784640397453623778779272877696325703170107391]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 10864527253357998091619512246460935363896434289118024327682276903220051323561774899225045627164154726065200741002821275269291698636151059138476786585158188963911232975850907198829813708891100726242499694098099408746359624863570042527920643910835925855537621650866435783011230767490545508681618702309300755682060917466696755360036540738046781127757763744330740191804102228791151535772122476538676694364834036681878788221466308354900070401159159081739437063236514812105021817056595366873743656541278773297406846118967871924280418126379972104878833906856152383848334889170073872864323936218719614577439001794181586752729243569640268359972923843421920530724782915104902043448326711504016097386717205871948058935696729768615923951916715335794350668193323532449174399663282770170825208377879160053846375358733802325507157035537626078871605898969613397358919896213099334619225909343751946730625888560555753320113387223142041374829897621810462892444226833994433156645800121403324444505097998460730638171926055314311124420061385952301533257364332727983674205344319934935065941543309901629314999893705966735111238005418315149730828463441199804534549429659307975688786508856730821472547819350254137047627700342209829755106271369988163282423364911042959890797724010718855211016073238002634072501317071119749756763568066753031117976879874263590100343579617411792342595360305587578670106013856916305308791804440885204401250862024594320698097484131169870126281603042346688924165377756144940171571172524273461264639404468528793387201306880806894454314332151438246768472770078575414908213051591982124022134732921947739221315452784586164709156806445420153216200580012182162807448918980541443624020411030504638796520768616133993530933196076866308137342860578774841644264993308445488297095106710309509677146867523232090291727399225781625577941331109647273419603745098060760124888461699140802984856900898373110434187542037462128377859550149089278332271021130393152455416150737566994703800036415027720852249531586235107118076920673742677327715368365319272420857482516875787108281127506441429041915811817102685423191692777341490923719696722486357891144789358996374225392155806501036528903791248523951619330790971274452894840537760680991531811871540611443320536903853757379977598970264998157453771170750978228722844394286635304590531959671219615680781066985781333277653807042274905907524802140497905386708443326698970086137090069748778992412744602826503588682843166909582947933419412560763440924374358638096755524374526469676444296609130472562653960187282688639968798906110610343638175471628139612808982467403412459017024184741420688001303342029426135069520394045906519657875256132914339501950434517900140852961740554532961869223997774240427705263329638525713936011654359409189605820771839800041272643235144023615742608146073244)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [11419293827322253796378348774783564058076653588,2967432401262328450003216431404924345886745,169926009055267282424221832586818212834267060516440797733933567521332749219784582981760354399491188235638333917263824318892189848,1392033866180749577619526122882614367094555725109027170891536607086591154272592218141271048309441869861966496481962800883202097522932,169926009055267282424221832586818212834267060516440797734817112381710270357521897824405200281714038234156858520927838505959270803,126216378073166651536239444538516647779678711456008377888431347307707205294543083822984968240818114051161827819,125409066560338146364152435583370313176518320579821142932875716036243008442159937170544321710123349809494600172,309096766336340467861608019448335884652510358270303183082555952272661805212243197774824154275245242719530152641014254,36997412984051461460904276283075057,25122783185276725277529779626189769580774984609313146889650926750898791007447615731651508479009187350737789047564625555213724828620138999,1057713031790308716402989317323287080645867171386266225014530197145306143614108132792336495682938178164388066863610,575864912923264636514001325199873232813050199360844492655399104439605639084449843080990758422904809585920006652156794930047483,309096766483128864243384791495388078558512402822164740899831646027395181145436643207743685440753524005454362221586941,350927144685873735403307583886126590463]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 508984845470287886921371076296692662482411988275918856623499289335324787415758584930092884890189075940859895259016250582518209534302643127295950077208699169470327373512155997812377807695783331025921072110473961016408177094044465905748108917135159361690932828398147765366586068134378589711290467368202862090102632881357666215339612319582334838435065043963300458937164376444697583252855171162760089477718175137915956169310923324621213060452485974442222684015569052393543772012992182275320531672955096404998952590039614756603592217379537716148076848768574360020190855386128915637617657696134981398446023673316849788140197168596637378439361310088112480036589194440786654430169923659647798175107467729943953819064950001615818749815714490610920136736622638131171728855084890508893998247759024650951332209624850335311635039914692763893508285536787153650865620768295542046163017907581241232479702273694485116854971551436190814466367621389404713727119068910066841931227020637526901712190402908126262450317013707852014905416916737666820520394131429371670507233840586320917020503081554568942594292852353847484700957129283936940060805870845312572205486766105442481092843816358100592219595575645321045627998857498598817387185856483494248614970599301656976234889882011502578976343748865683995686124040682657477695183925477314825721081845466896221924856459574303671010465159583643858042430420870899745313175491647123005812682797182768506461162064109727352214559521071869069831455336418778967499234956026009012508121464770415435544950784139673470632046150659920817836645152661594996647580819531917821309812558950012241895447040435839422681045791714148688590499311015492025767162871209060668748928395796082881517734327641777529303154559214795526101460199545684796824319172372358811318433703089749186362875348160197787137101666993726855361738249898669737619434315058570979614840967779101742271349779699274908047689859077764925957872218780276451606429508829587786913020355109547214233797848305516648312319796000867537749355496380677425989399583085390175575536460548621466073376800393596183365621890416452048294031533514148193415698296277251433376981272894689645594824786564228441607566581074806017171918573995446227035324426284928690599944593125947460131359724620501977641080564962843245769332253064035186033527397028902689687244674646351828810412524543442220876443439120071277343304365719610704778378789725254281388345009740249230487764195612313543099221664072207387236084253521320737630673882529169788522898692401386918895788339320625648838856109041956239235646060490650106774363138185112083991241171976260849901534072796374339820303199283860468819663276508533540750412346877895290969851455954052003691546575848440103046141102508667569519011979317444938140826634664692340187264286472967896783363955941113628755187885757282494774453057163924076185671925880754845742740887708703447886047280661088)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [298741730131311937701627030150808698544606784000,2464099878876935953701041271144925831384888835680769,37731153547164116908207193936407112290074086116471755885603844824042852508385404371336674988717363234971553212930,298741697464204713291534537666738298703801592324,1017130215942058372807361732741742410798899111737045794828799735461160239111531964746089144692797276202838809225733,37731153547166030919465366253162038416633884829662698862192167198422727621771347445932945017411575838513159055878,23595130411370555357778482322758512825625324039,68026454319461856527188637733260292971251142334457709524389722742035984341535668067112561893200493918508181717611029047816,979854148068272091814299896709502060912896014047219645341100401562027808015961552663676405822226812008568616757788,986768257431958256837206527586449861708986287744759035540295877780826153204193771398046364757241678450988377287197,11419337378810406434728347902515226227193424478,1897364677730398546235270368061058090490541003280166131874483181400226293073685283,319628748785802942231895774834859518708701864172749575181334512509621308370546504709454293971127825261026998901019080242483814036760800089,2582558971696766958096436217808961278652366247800129082095942506370552670719674095443011898980731287964959184962086611849,2432113135650777994,20742921027254306936550516673195582621370490785697434941433394262483332387639846203151353044690223750557313817603370714770316,2592645888589828642099649540873028707018188823308431359107120120693746689564171804864512763602272708475538380866657037248,37731153547164116274053447585149397752738511189460181078244915750274212376955771831474876250624477209764896549828,1649378821399606134320884539022215119775936768056854444505965665173888093764441840869346772958228135074520675184196632867420366841939655049456594,4762839590477105009515328414223261783719303104537932086019996252165998124769481275176320438053753048607997257681370736558243687412,1392048759110892419411377872906118947272503801043481830999972086839695986692578928106506337076904991033286455596376688155378162183161,24577626399111388736276630479594149414653495905763087251159247452886055620512958459658293100045131001961900975536533638766127783727967231]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1514331551081944569525679087308825844931468678341632916818635733711738249509922369867671263535275819056577555165493158213339928319222582621265331206807620254984013897226285947769736560815129633563221444894626988130751299347001238567448027312004847671355569131992153105954858130765273024708320056405707919987180336978284745843668196235087381194399612732968275355925269949119684135228343878979864503168217255047376759604588903383449687704454660659968072156221879459755849087200582058297172712524137132302695068444473777286029968562086786705392264617427397571021679376703982129973231858270709644448365932830074364553057565087708431522066760450148979725583488741208496945240549608159952554642745711516183397199562619423048515860184216818615203322338503428792178397732708309925211372318560820600228578240923091311701888420384849504877222599770661463795500736053054694049162559938711337779678462396074135219127539261479213174913471994169100119332182533231279178544512094282404994522229388980750522345398314532866360710315597347784293560859757759454748940548570845115424372018036948159453368218565438365315186275594637600412757903062535828433773083017313661377036367428410501657124250720262023834157062551683693993249415144535809805895949372802047203486977585891727697032629729386049143470470120203957662441267322256771501227006098720076998174351915074302613875006005383299493521922940172320450886665443166595628967360555707337594527928077605368941990805173780368913478849851136113088021042345180834927430361043492933728627165650924067870162871213872842954305302767058482295003455628046373092495066418723218368966996008809028718256587940469489141272619791628165116152672438655390826257507427896388464954501641864228118751905812259160818070987737914030999104084605176570375800228574383933320149829816372931937972648134496309222872271770157629645138260127370961281675895046868945354445385928092122760808794362914096972399620514213930188413690699076977967921740336977761133695318363191155033405970135103735832390610296830550324960338986725000719673321453796618003078773179392195954602797338669540777935633790658051874887022791460478085830204221580482519619086867981052054916923027058865917761445645047316198586334751103820109341705931294721750122129427043385097025988406391594006833466089213127879427778277132621169053903582917241177719508686605487255963437080982120553892544446828678944766533280331584935371220105268561890748329351033886549341808136342181974738117580902198332973777716218978234690503731653467847861583556048425815455878118233902447881469862962416328300832137326765634343355268150620408939564008492025191185751976329761223212946509995996502441684054616763261266911478168770426576848052273189401805272320393768931120454708991551094284191286770121457401028032108820696297494263694296423730601972831817507643730716565268785619046226011731014064677117387352261318706521883353462360244395582296118879045007503466131973042252419145393801242)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [37731153547164116274053443109058144856012569690621248203509500720831140482531837569158396209717210552711380053337,8664785156279420608391511715465315570744941823444431362439073631414992795834729513517744183710605060468522948432604508,287712713940629569909669472637674204524095881150484982791104351563956441563428297094061812472070285471600970795800949504088321452,2532094851959754264715639576097717287179359512756228712735580180614315170347543872779436968965397061431647690209227812331,70971833086654736637264920538866971099349567055846890934635366798997272445323448184556308422654953466849068150893750365693,36654863282286227710909059736204153377642532408004963548087687351276399266009643071532142820273374443187767940304705992162970427305471]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 21207414377086103015440079040005223954763321241355242736952615981738644506643949848040439002109717370983601665049333840852754952418978994578326792977552589907088946272598251310922408821745565203025892242260186072302474086335400206522327046562504747849274195334227649900840876086707629472746341552245134531071152181153469195924692524684876034826159304132646444555545608104101728396833499034696120632916115636896328097483094612478453228493059618206975723086068493244200114491202657280119236877437751483680799281941412725869288718368422844869286811718782626035730203973241941517823567004712760994687189437235556863725800488909597089932417150872246349534677565827099273453656941383227312741749806768699122799644265470814159484812245479848577167702596982814613638240243501253815262773623333062699566308631225351050606107055826274519764365797442036108033061940581064488041544303333282353869296237009208528205561368419662663634282344339143956795189165884962944278161973600520743805524379545528151175767753985279382365599315069298560432470405915392494503677369415204635408145515566016925816820535822581198876306103034308885017406955618562760317093025146439309459055386751376241898572736857145435759952260260677960633132921057301592097871706569309437278443813608572727053518128565513504677222963397501328768599983626504030757634451807890698034793270513813444176168621978251722274410838390045130080967704639388325314215185531175335707252366390922538791403311500899576698816998608803335243133896223926927522254088440208634825729567066020305827864438771671022025293521563894895132012908459684866187096056606949681456095401725734362182004926318407577309636533084743889968872215808903723410560735046355733853885434295241192017458168136510768504091890287462551297195782485221445500667511231335913279201661377086478414829353041116920444220089577617893918319138529408850108460254291106774363165277700920825573440746260274397965362040150414119206194394117565378170864184186266379986636570115618828745158010561953251902540983049571260677016372572528192000203635303733881181730869920414430537352418467791468752449074919069103087683206941799250749327959615142282993993348015723033567618106043165904332987158476512545986947059529428469432330820163973686581737887737064234125658676271992011060027013070147269526588758516414429510345380433470077102529802219124322336775444203310483332064097030252133965962706759149624177252025784618176189840811956856946844206698623823557427687550413891725475692474936359803667018973552281673133042458937860128715277720597453219582111311809299227361370355447397656858867985885499411727242132414602630525861871594168669693028288567382776985505415127636506845067785017181789355596341686344713309981737015786560793575343228684467969077657422446861637700888593877323703893613984886143707161478753739359092254059481347817074525101902)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [562238001036109272749028252199253762146972099531086904358298566065577641587865275707226061677268687761090]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 195 s15 11776 (Replay.Compact.unpack 195 11776 1973174503596253939207922190749358047004283335281049970870435163457987000579793396333395793507116986015472340729381692233458392242247351218979117936598537335384662412661085370338234712856326312368155399965978597948794607024300351209955631556612802211232419005052816085861700614370268169415648198314037649891264676594490706396577394227145598061281928566327895557627361457164789494213202965397458246583139663169687013279910294750260168198674939706200962737513249007293319018966709370770814575969244244733589840791975795899366032036155462723474507611176885546081628856978138689180435153631490176164236599243598823072383126590309004917874281022140819770038834933639828314462814509822222500205226654526841776788039451459815351578067921324409622742437285272394863574923142410534282139132075492844970232656835958420270060943760832739152373856614808957449178221202631481323047675486959196792966005943977088163221281369759238613851668261959149956958079068988907187621561981790729329733939659773002056443674577557080740086362320782021519608713783526163410994384688856821292291742918789304)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503058265649200513484480371540101514891005842123250280911567453528523336 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))) 11970
  rw [show get s16 11970 = 3618503058265649200513484480371540101514891005842123250280911567453528523336 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503058265649200513484480371540101514891005842123250280911567453528523336)
    (b1 : f 1 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b14 : f 14 = false)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b28 : f 28 = false)
    (b29 : f 29 = false)
    (b32 : f 32 = true)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b67 : f 67 = true)
    (b73 : f 73 = false)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b79 : f 79 = true)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b102 : f 102 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503058265649200513484480371540101514891005842123250280911567453528523336 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503058265649200513484480371540101514891005842123250280911567453528523336 : Nat).testBit z.val → z.val=3 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=28 ∨ z.val=45 ∨ z.val=53 ∨ z.val=56 ∨ z.val=58 ∨ z.val=65 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=135 ∨ z.val=146 ∨ z.val=153 ∨ z.val=155 ∨ z.val=159 ∨ z.val=173 ∨ z.val=181 ∨ z.val=205 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b3,b4,b12,b13,b14,b22,b26,b28,b29,b32,b49,b51,b61,b65,b67,b73,b76,b77,b79,b86,b90,b102,b112,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have b14 : plus l z d 14 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j13.mp (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => j10.mp (eq.mp a))
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j7.mp (eq.mp a))
  have b32 : plus l z d 32 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j11.mpr trivial)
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
    exact eq.mpr (j8.mpr trivial)
  have b73 : plus l z d 73 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 73 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 8 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j9.mp (eq.mp a))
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
  have b79 : plus l z d 79 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 79 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j12.mpr trivial)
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
  have b112 : plus l z d 112 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 112 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j6.mpr trivial)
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
  exact block27 (plus l z d) result b1 b3 b4 b12 b13 b14 b22 b26 b28 b29 b32 b49 b51 b61 b65 b67 b73 b76 b77 b79 b86 b90 b102 b112 b113 b125
