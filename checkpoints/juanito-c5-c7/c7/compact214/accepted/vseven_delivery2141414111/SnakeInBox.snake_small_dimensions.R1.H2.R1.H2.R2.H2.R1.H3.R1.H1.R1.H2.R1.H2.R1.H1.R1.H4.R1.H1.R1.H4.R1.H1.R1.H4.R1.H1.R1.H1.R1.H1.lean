import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 138003407855771)) (leaf 52883652708)) (.fork (leaf 53942691) (leaf 66528440279095))) (.fork (.fork (.fork (leaf 4440493) (leaf 1010214688548219814063071363096)) (leaf 473846227747)) (.fork (leaf 57285435) (leaf 117110136316053)))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 708149458509379421723259224078)) (leaf 455456154355)) (.fork (leaf 55777923) (leaf 96218744414351))) (.fork (.fork (leaf 4522393) (leaf 56628003282983)) (.fork (leaf 39729766433) (leaf 130307766132963))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 139105066770555)) (leaf 443509318355)) (.fork (leaf 54893079) (leaf 72020360470531))) (.fork (.fork (.fork (leaf 4473269) (leaf 1138976170883397857448144502860)) (leaf 29140078338053)) (.fork (leaf 58383297) (leaf 124808194449539)))) (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 911196409186092209084383756336)) (leaf 464584073995)) (.fork (leaf 56498907) (leaf 106114751766697))) (.fork (.fork (leaf 4972718) (leaf 62128917192781)) (.fork (leaf 47245819920) (leaf 134702322065461))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 22 44 7 (by decide +kernel))⟩,⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 138005018599603)) (leaf 435857973953)) (.fork (leaf 54499815) (leaf 69823216607263))) (.fork (.fork (.fork (leaf 4456873) (leaf 1059748007188411278803332268172)) (leaf 478410187567)) (.fork (leaf 57826173) (leaf 124801482793059)))) (.fork (.fork (.fork (.fork (leaf 4260193) (leaf 822024830477183337389646970892)) (leaf 460020114175)) (.fork (leaf 56138415) (leaf 102814740209691))) (.fork (.fork (leaf 4538837) (leaf 61029808365607)) (.fork (leaf 43488321625) (leaf 132506789159081))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(monoC true 10 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,(incC true 31 62 11 (by decide +kernel))⟩,⟨(monoC true 28 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,(incC true 19 38 6 (by decide +kernel))⟩,⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 140204577906811)) (leaf 451160662759)) (.fork (leaf 55417431) (leaf 85222285795459))) (.fork (.fork (.fork (leaf 4489665) (leaf 1228113899115955198962762645616)) (leaf 53328528793617)) (.fork (leaf 58384753) (leaf 128108474425541)))) (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 935920755438411884356153589818)) (leaf 467805692693)) (.fork (leaf 56892171) (leaf 111610833232003))) (.fork (.fork (leaf 53008689) (leaf 65427854876743)) (.fork (leaf 50467438656) (leaf 136904835899561))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 13 26 6 (by decide +kernel))⟩,⟨(monoC true 15 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,⟨(endC h 55 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 138004616012003)) (leaf 54225993848)) (.fork (leaf 54155709) (leaf 68725987057749))) (.fork (.fork (.fork (leaf 4440549) (leaf 1030033819615609698666218127392)) (leaf 475457037097)) (.fork (leaf 57613155) (leaf 120406926254107)))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 747768376060085868192602570766)) (leaf 456932729593)) (.fork (leaf 55958169) (leaf 97318524526761))) (.fork (.fork (leaf 4538769) (leaf 56630687899719)) (.fork (leaf 42682916941) (leaf 132504104607917))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 59 (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(incC true 29 59 11 (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩,(incC true 17 35 5 (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 140200686117039)) (leaf 445254361817)) (.fork (leaf 55220799) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 4489617) (leaf 1193447346517305449837751713954)) (leaf 44531361898505)) (.fork (leaf 58384713) (leaf 125909316427875)))) (.fork (.fork (.fork (.fork (leaf 4407695) (leaf 911196409186092210184164016208)) (leaf 466194883345)) (.fork (leaf 56695539) (leaf 106115691372719))) (.fork (.fork (leaf 5021876) (leaf 62129856897071)) (.fork (leaf 48856629288) (leaf 136901614280857))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩,⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel))⟩,(incC true 23 47 8 (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 25 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 139100905971885)) (leaf 437603017411)) (.fork (leaf 54696447) (leaf 69826975162423))) (.fork (.fork (.fork (leaf 4465183) (leaf 1109271653573455062324326301760)) (leaf 22541129293829)) (.fork (leaf 58039191) (leaf 124805778268291)))) (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 871577492225609515379708264480)) (leaf 461765157637)) (.fork (leaf 56318661) (leaf 103915996749877))) (.fork (.fork (leaf 4555249) (leaf 62127843418129)) (.fork (leaf 45099130993) (leaf 133605897822307))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 140204578857083)) (leaf 453979579121)) (.fork (leaf 55597677) (leaf 94018647187587))) (.fork (.fork (.fork (leaf 4506001) (leaf 1247920940039705221737177874552)) (leaf 53332555767885)) (.fork (leaf 58399683) (leaf 130303738617901)))) (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 985462537371051437238592258062)) (leaf 472235418401)) (.fork (leaf 57088803) (leaf 114912724066449))) (.fork (.fork (leaf 53401953) (leaf 66527500754985)) (.fork (leaf 51809779796) (leaf 137997233135739))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 15 31 5 (by decide +kernel))⟩,⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(incC true 27 55 9 (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 4 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 138004481400955)) (leaf 53689057392)) (.fork (leaf 53975463) (leaf 68723570810925))) (.fork (.fork (.fork (leaf 4440525) (leaf 1010224360840251973481186525208)) (leaf 475188568873)) (.fork (leaf 57449295) (leaf 119311441666201)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 737863646672391243276268879882)) (leaf 455724622579)) (.fork (leaf 55810695) (leaf 97318390276241))) (.fork (.fork (leaf 4522433) (leaf 56628540203047)) (.fork (leaf 41743278143) (leaf 132503030833297))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(incC true 29 59 9 (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(incC true 16 32 7 (by decide +kernel))⟩,⟨(monoC true 17 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 139105067163771)) (leaf 443777786579)) (.fork (leaf 55056939) (leaf 80823433846787))) (.fork (.fork (.fork (leaf 4473317) (leaf 1158785629216065251710269030484)) (leaf 40133315338245)) (.fork (leaf 58384681) (leaf 125907840344261)))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 911196409186092210184163819568)) (leaf 464852542219)) (.fork (leaf 56531679) (leaf 106115288703129))) (.fork (.fork (leaf 5014111) (leaf 62129454243913)) (.fork (leaf 48051224604) (leaf 134705544077493))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 8 16 6 (by decide +kernel))⟩,⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 22 44 9 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 138005152948451)) (leaf 437334549187)) (.fork (leaf 54532587) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 4456905) (leaf 1079557465668652625655670014100)) (leaf 11545476112387)) (.fork (leaf 58006419) (leaf 124802288115811)))) (.fork (.fork (.fork (.fork (leaf 4276535) (leaf 841863304062557166928214392852)) (leaf 460288582399)) (.fork (leaf 56171187) (leaf 103915459813421))) (.fork (.fork (leaf 4555181) (leaf 62125695672337)) (.fork (leaf 44562194537) (leaf 132506789388489))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 4 8 2 (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 140204578660475)) (leaf 452637237995)) (.fork (leaf 55450203) (leaf 89619526868995))) (.fork (.fork (.fork (leaf 4489725) (leaf 1247920940039705221736103870584)) (leaf 53331750412305)) (.fork (leaf 58384765) (leaf 129207851573347)))) (.fork (.fork (.fork (.fork (leaf 4424105) (leaf 945862961526514563876414799934)) (leaf 470758843163)) (.fork (leaf 56924943) (leaf 112713163448397))) (.fork (.fork (leaf 53205321) (leaf 66526963769417)) (.fork (leaf 51004375112) (leaf 136905372803273))))) :=
  ⟨⟨⟨⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 14 28 6 (by decide +kernel))⟩,⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,⟨(endC h 61 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 23 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 138005018271867)) (leaf 54628696190)) (.fork (leaf 54335955) (leaf 68727060930605))) (.fork (.fork (.fork (leaf 4456847) (leaf 1049843277800703140339202981928)) (leaf 476933612333)) (.fork (leaf 57645927) (leaf 120409073868827)))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 812149115899509319876720771140)) (leaf 457201197817)) (.fork (leaf 55990941) (leaf 99517413531813))) (.fork (.fork (leaf 4538825) (leaf 57731273482311)) (.fork (leaf 42951385169) (leaf 132505178579145))))) :=
  ⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(incC true 30 61 11 (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,(incC true 17 35 7 (by decide +kernel))⟩,⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 140203907735727)) (leaf 448207512287)) (.fork (leaf 55253571) (leaf 85221748859011))) (.fork (.fork (.fork (leaf 4489633) (leaf 1228113899115946189564484649072)) (leaf 52228882915343)) (.fork (leaf 58384725) (leaf 127008827564131)))) (.fork (.fork (.fork (.fork (leaf 4407727) (leaf 931005867666333557035696324664)) (leaf 467537224469)) (.fork (leaf 56728311) (leaf 107212249784323))) (.fork (.fork (leaf 5218911) (leaf 65427854778423)) (.fork (leaf 49796268086) (leaf 136903762026649))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩,(incC true 11 22 6 (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 24 49 7 (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 139104664461493)) (leaf 440556167885)) (.fork (leaf 54860307) (leaf 72018749857795))) (.fork (.fork (.fork (leaf 4473241) (leaf 1129071441495703231432567619656)) (leaf 26941189365777)) (.fork (leaf 58203051) (leaf 124807791796355)))) (.fork (.fork (.fork (.fork (leaf 4292961) (leaf 871577492225609516479488327712)) (leaf 463241732871)) (.fork (leaf 56351433) (leaf 106113677861009))) (.fork (.fork (leaf 4563499) (leaf 62128917192721)) (.fork (leaf 46574649350) (leaf 133606032564323))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 6 13 4 (by decide +kernel))⟩,⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 653673446877058986333161201670)) (leaf 454248047345)) (.fork (leaf 55630449) (leaf 95115071168557))) (.fork (.fork (.fork (leaf 4506057) (leaf 1257824460501553204927940493436)) (leaf 53332689936415)) (.fork (leaf 38521659407) (leaf 130306155323469)))) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 990414902064831194602836918288)) (leaf 473577759523)) (.fork (leaf 57252663) (leaf 114912858317001))) (.fork (.fork (leaf 53582199) (leaf 66528037642343)) (.fork (leaf 52212482138) (leaf 138001394393243))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(monoC true 16 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(incC true 28 56 8 (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 138003542139035)) (leaf 53286355050)) (.fork (leaf 53959077) (leaf 66528440279127))) (.fork (.fork (.fork (leaf 4440501) (leaf 1010224360840220446634527490072)) (leaf 473980461859)) (.fork (leaf 57432909) (leaf 119311307448473)))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 732911281978543932467369525284)) (leaf 455590388467)) (.fork (leaf 55794309) (leaf 97318389293101))) (.fork (.fork (leaf 4522421) (leaf 56628540153895)) (.fork (leaf 40266702889) (leaf 131404458745903))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(monoC true 26 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(monoC true 17 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 139105067032699)) (leaf 443643552467)) (.fork (leaf 55040553) (leaf 72022507954179))) (.fork (.fork (.fork (leaf 4473289) (leaf 1158778375661147563935220793428)) (leaf 37933755179011)) (.fork (leaf 58384657) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 4325729) (leaf 911196409186092210183895384112)) (leaf 464718308107)) (.fork (leaf 56515293) (leaf 106114751783085))) (.fork (.fork (leaf 5014110) (leaf 62129454243881)) (.fork (leaf 47380054034) (leaf 134702859460661))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 8 16 5 (by decide +kernel))⟩,⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(endC h 7 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(monoC true 21 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 138005018599635)) (leaf 435992208065)) (.fork (leaf 54516201) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 4456897) (leaf 1064700371882249584611865772078)) (leaf 7147429601283)) (.fork (leaf 57842559) (leaf 124801751244899)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 827006209981051255601953816590)) (leaf 460154348287)) (.fork (leaf 56154801) (leaf 102814740275227))) (.fork (.fork (leaf 4555177) (leaf 61029942616163)) (.fork (leaf 43756789853) (leaf 132506789388457))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩,(incC true 3 7 3 (by decide +kernel))⟩,⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(incC true 19 38 7 (by decide +kernel))⟩,⟨(monoC true 19 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 681) (leaf 140204578398331)) (leaf 452503003883)) (.fork (leaf 55433817) (leaf 87421576536091))) (.fork (.fork (.fork (leaf 4489713) (leaf 1238016210762704572061983604852)) (leaf 53331750395921)) (.fork (leaf 58384761) (leaf 129207851311203)))) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 940910596906454227163330347068)) (leaf 470624609051)) (.fork (leaf 56908557) (leaf 112711552868493))) (.fork (.fork (leaf 53188935) (leaf 65427989127267)) (.fork (leaf 50601672770) (leaf 136905372803241))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 14 28 5 (by decide +kernel))⟩,⟨(monoC true 15 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,(incC true 26 52 8 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 138004750229731)) (leaf 54494462076)) (.fork (leaf 54319569) (leaf 68726792233005))) (.fork (.fork (.fork (leaf 4440565) (leaf 1049828770395719859609753681960)) (leaf 476799378221)) (.fork (leaf 57629541) (leaf 120406926319643)))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 767577834835439091427274178582)) (leaf 457066963705)) (.fork (leaf 55974555) (leaf 98416693764227))) (.fork (.fork (leaf 4538779) (leaf 57730333745161)) (.fork (leaf 42686259806) (leaf 132505178579089))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 140200686117047)) (leaf 448073278175)) (.fork (leaf 55237185) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 4489627) (leaf 1198399711211152762293703704676)) (leaf 47832447049751)) (.fork (leaf 58384719) (leaf 125909316690019)))) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 931005867666333555936184696888)) (leaf 466329117457)) (.fork (leaf 56711925) (leaf 107211712913411))) (.fork (.fork (leaf 5218380) (leaf 62129856897103)) (.fork (leaf 49259331630) (leaf 136903761928345))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(monoC true 14 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel))⟩,⟨(endC h 38 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 23 47 9 (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 22 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 577) (leaf 139104127393965)) (leaf 440421933773)) (.fork (leaf 54712833) (leaf 69827109511271))) (.fork (.fork (.fork (leaf 4473219) (leaf 1129071441200555326253214793800)) (leaf 25840603766799)) (.fork (leaf 58186665) (leaf 124806046703747)))) (.fork (.fork (.fork (.fork (leaf 4292895) (leaf 871577492225609516479219892256)) (leaf 463107498759)) (.fork (leaf 56335047) (leaf 103915996946493))) (.fork (.fork (leaf 4555259) (leaf 62127843418185)) (.fork (leaf 45636067449) (leaf 133605898084451))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,(incC true 6 13 3 (by decide +kernel))⟩,⟨(monoC true 11 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(incC true 21 42 7 (by decide +kernel))⟩,⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 30] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 140204713140347)) (leaf 454113813233)) (.fork (leaf 55614063) (leaf 95115071037483))) (.fork (.fork (.fork (leaf 4506025) (leaf 1252872095844639916863203786938)) (leaf 53332555800661)) (.fork (leaf 38118957065) (leaf 130304812884013)))) (.fork (.fork (.fork (.fork (leaf 4424177) (leaf 990405230067978467210733617168)) (leaf 472369652513)) (.fork (leaf 57105189) (leaf 114912858316945))) (.fork (.fork (leaf 53565813) (leaf 66527500755017)) (.fork (leaf 51944013910) (leaf 138001260044443))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,(incC true 15 31 6 (by decide +kernel))⟩,⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 138004481663099)) (leaf 53823291506)) (.fork (leaf 54139323) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4440533) (leaf 1015176725534081272640691126410)) (leaf 475322802985)) (.fork (leaf 57465681) (leaf 119311441764505)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 742796666782183246296282071052)) (leaf 455858856691)) (.fork (leaf 55827081) (leaf 97318390292525))) (.fork (.fork (leaf 4530727) (leaf 56630151028807)) (.fork (leaf 42548682827) (leaf 132503030833321))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,(incC true 16 32 8 (by decide +kernel))⟩,⟨(monoC true 17 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 139105067229307)) (leaf 445120127705)) (.fork (leaf 55073325) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 4473337) (leaf 1158785629363652716749034520660)) (leaf 40134925950981)) (.fork (leaf 58384685) (leaf 125908377247941)))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 911196409186092210184164016176)) (leaf 466060649233)) (.fork (leaf 56548065) (leaf 106115557138605))) (.fork (.fork (leaf 5021748) (leaf 62129722466349)) (.fork (leaf 48453926946) (leaf 134705812644067))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 9 19 5 (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 23 47 7 (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 25 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 138005287166179)) (leaf 437468783299)) (.fork (leaf 54680061) (leaf 69826572574823))) (.fork (.fork (.fork (leaf 4456945) (leaf 1109271653573446052925511303232)) (leaf 18144022454287)) (.fork (leaf 58022805) (leaf 124805644050563)))) (.fork (.fork (.fork (.fork (leaf 4276567) (leaf 846815668756404478836625424406)) (leaf 461630923525)) (.fork (leaf 56187573) (leaf 103915728511021))) (.fork (.fork (leaf 4555189) (leaf 62125695672361)) (.fork (leaf 44964896879) (leaf 132507057627309))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 4 8 3 (by decide +kernel))⟩,⟨(monoC true 11 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(incC true 20 41 7 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 140204578791547)) (leaf 452771472107)) (.fork (leaf 55581291) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 4497955) (leaf 1247920940039705221737177612408)) (leaf 53332287332425)) (.fork (leaf 58384767) (leaf 129207986053219)))) (.fork (.fork (.fork (.fork (leaf 4424109) (leaf 955748349207967563039883952259)) (leaf 470893077275)) (.fork (leaf 57072417) (leaf 114912723574861))) (.fork (.fork (leaf 53385567) (leaf 66526963769429)) (.fork (leaf 51407077454) (leaf 136905641205941))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩,⟨(monoC true 16 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(endC h 62 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,(incC true 26 52 10 (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 4 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 138005018534011)) (leaf 434381398715)) (.fork (leaf 54352341) (leaf 68727329169461))) (.fork (.fork (.fork (leaf 4456857) (leaf 1049843277800734667185862017064)) (leaf 478275953455)) (.fork (leaf 57662313) (leaf 121510330736837)))) (.fork (.fork (.fork (.fork (leaf 4260113) (leaf 817101480593356630685620125706)) (leaf 457335431929)) (.fork (leaf 56007327) (leaf 101716973658265))) (.fork (.fork (leaf 4538829) (leaf 61029808201775)) (.fork (leaf 43219853397) (leaf 132505178595533))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 2 4 2 (by decide +kernel))⟩,⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(incC true 31 62 10 (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(incC true 17 35 8 (by decide +kernel))⟩,⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 140203907735759)) (leaf 451026428647)) (.fork (leaf 55401045) (leaf 85222151577731))) (.fork (.fork (.fork (leaf 4489645) (leaf 1228113899115955196763739390064)) (leaf 52232641437727)) (.fork (leaf 58384737) (leaf 128108474212521)))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 931005867666333557036501631032)) (leaf 467671458581)) (.fork (leaf 56875785) (leaf 107213323526147))) (.fork (.fork (leaf 52822711) (leaf 65427854876711)) (.fork (leaf 50064736314) (leaf 136903762043033))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(incC true 13 26 5 (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel))⟩,⟨(endC h 47 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 24 49 8 (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 1 2 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 601) (leaf 139104933028021)) (leaf 440690401997)) (.fork (leaf 54876693) (leaf 72019286728707))) (.fork (.fork (.fork (leaf 4473257) (leaf 1129071441495734758279226654792)) (leaf 26941189365801)) (.fork (leaf 58219437) (leaf 124807926014083)))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 871577492225609516479488393248)) (leaf 464449839883)) (.fork (leaf 56367819) (leaf 106114751766673))) (.fork (.fork (leaf 4972590) (leaf 62128917192777)) (.fork (leaf 46843117578) (leaf 133606435217507))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(incC true 22 44 6 (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 673482905652448238364382052364)) (leaf 454382281457)) (.fork (leaf 55646835) (leaf 96218475782191))) (.fork (.fork (leaf 4506085) (leaf 53332690001951)) (.fork (leaf 38655893521) (leaf 130307497500845)))) (.fork (.fork (.fork (.fork (leaf 4440475) (leaf 990414902064898750246514917392)) (leaf 473711993635)) (.fork (leaf 57269049) (leaf 116008879808643))) (.fork (.fork (leaf 53598585) (leaf 66528305913909)) (.fork (leaf 52615184480) (leaf 138001528610971))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(incC true 15 31 8 (by decide +kernel))⟩,⟨(monoC true 16 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(incC true 28 56 9 (by decide +kernel))⟩,⟨(monoC true 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 138003407855771)) (leaf 52883652708)) (.fork (leaf 53942691) (leaf 66528440279095))) (.fork (.fork (.fork (leaf 4440493) (leaf 1010214688548219814063071363096)) (leaf 473846227747)) (.fork (leaf 57285435) (leaf 117110136316053)))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 708149458509379421723259224078)) (leaf 455456154355)) (.fork (leaf 55777923) (leaf 96218744414351))) (.fork (.fork (leaf 4522393) (leaf 56628003282983)) (.fork (leaf 39729766433) (leaf 130307766132963))))) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 139105066770555)) (leaf 443509318355)) (.fork (leaf 54893079) (leaf 72020360470531))) (.fork (.fork (.fork (leaf 4473269) (leaf 1138976170883397857448144502860)) (leaf 29140078338053)) (.fork (leaf 58383297) (leaf 124808194449539)))) (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 911196409186092209084383756336)) (leaf 464584073995)) (.fork (leaf 56498907) (leaf 106114751766697))) (.fork (.fork (leaf 4972718) (leaf 62128917192781)) (.fork (leaf 47245819920) (leaf 134702322065461)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 138005018599603)) (leaf 435857973953)) (.fork (leaf 54499815) (leaf 69823216607263))) (.fork (.fork (.fork (leaf 4456873) (leaf 1059748007188411278803332268172)) (leaf 478410187567)) (.fork (leaf 57826173) (leaf 124801482793059)))) (.fork (.fork (.fork (.fork (leaf 4260193) (leaf 822024830477183337389646970892)) (leaf 460020114175)) (.fork (leaf 56138415) (leaf 102814740209691))) (.fork (.fork (leaf 4538837) (leaf 61029808365607)) (.fork (leaf 43488321625) (leaf 132506789159081))))) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 140204577906811)) (leaf 451160662759)) (.fork (leaf 55417431) (leaf 85222285795459))) (.fork (.fork (.fork (leaf 4489665) (leaf 1228113899115955198962762645616)) (leaf 53328528793617)) (.fork (leaf 58384753) (leaf 128108474425541)))) (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 935920755438411884356153589818)) (leaf 467805692693)) (.fork (leaf 56892171) (leaf 111610833232003))) (.fork (.fork (leaf 53008689) (leaf 65427854876743)) (.fork (leaf 50467438656) (leaf 136904835899561))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 138004616012003)) (leaf 54225993848)) (.fork (leaf 54155709) (leaf 68725987057749))) (.fork (.fork (.fork (leaf 4440549) (leaf 1030033819615609698666218127392)) (leaf 475457037097)) (.fork (leaf 57613155) (leaf 120406926254107)))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 747768376060085868192602570766)) (leaf 456932729593)) (.fork (leaf 55958169) (leaf 97318524526761))) (.fork (.fork (leaf 4538769) (leaf 56630687899719)) (.fork (leaf 42682916941) (leaf 132504104607917))))) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 140200686117039)) (leaf 445254361817)) (.fork (leaf 55220799) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 4489617) (leaf 1193447346517305449837751713954)) (leaf 44531361898505)) (.fork (leaf 58384713) (leaf 125909316427875)))) (.fork (.fork (.fork (.fork (leaf 4407695) (leaf 911196409186092210184164016208)) (leaf 466194883345)) (.fork (leaf 56695539) (leaf 106115691372719))) (.fork (.fork (leaf 5021876) (leaf 62129856897071)) (.fork (leaf 48856629288) (leaf 136901614280857)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 139100905971885)) (leaf 437603017411)) (.fork (leaf 54696447) (leaf 69826975162423))) (.fork (.fork (.fork (leaf 4465183) (leaf 1109271653573455062324326301760)) (leaf 22541129293829)) (.fork (leaf 58039191) (leaf 124805778268291)))) (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 871577492225609515379708264480)) (leaf 461765157637)) (.fork (leaf 56318661) (leaf 103915996749877))) (.fork (.fork (leaf 4555249) (leaf 62127843418129)) (.fork (leaf 45099130993) (leaf 133605897822307))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 140204578857083)) (leaf 453979579121)) (.fork (leaf 55597677) (leaf 94018647187587))) (.fork (.fork (.fork (leaf 4506001) (leaf 1247920940039705221737177874552)) (leaf 53332555767885)) (.fork (leaf 58399683) (leaf 130303738617901)))) (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 985462537371051437238592258062)) (leaf 472235418401)) (.fork (leaf 57088803) (leaf 114912724066449))) (.fork (.fork (leaf 53401953) (leaf 66527500754985)) (.fork (leaf 51809779796) (leaf 137997233135739)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 138004481400955)) (leaf 53689057392)) (.fork (leaf 53975463) (leaf 68723570810925))) (.fork (.fork (.fork (leaf 4440525) (leaf 1010224360840251973481186525208)) (leaf 475188568873)) (.fork (leaf 57449295) (leaf 119311441666201)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 737863646672391243276268879882)) (leaf 455724622579)) (.fork (leaf 55810695) (leaf 97318390276241))) (.fork (.fork (leaf 4522433) (leaf 56628540203047)) (.fork (leaf 41743278143) (leaf 132503030833297))))) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 139105067163771)) (leaf 443777786579)) (.fork (leaf 55056939) (leaf 80823433846787))) (.fork (.fork (.fork (leaf 4473317) (leaf 1158785629216065251710269030484)) (leaf 40133315338245)) (.fork (leaf 58384681) (leaf 125907840344261)))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 911196409186092210184163819568)) (leaf 464852542219)) (.fork (leaf 56531679) (leaf 106115288703129))) (.fork (.fork (leaf 5014111) (leaf 62129454243913)) (.fork (leaf 48051224604) (leaf 134705544077493)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 138005152948451)) (leaf 437334549187)) (.fork (leaf 54532587) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 4456905) (leaf 1079557465668652625655670014100)) (leaf 11545476112387)) (.fork (leaf 58006419) (leaf 124802288115811)))) (.fork (.fork (.fork (.fork (leaf 4276535) (leaf 841863304062557166928214392852)) (leaf 460288582399)) (.fork (leaf 56171187) (leaf 103915459813421))) (.fork (.fork (leaf 4555181) (leaf 62125695672337)) (.fork (leaf 44562194537) (leaf 132506789388489))))) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 140204578660475)) (leaf 452637237995)) (.fork (leaf 55450203) (leaf 89619526868995))) (.fork (.fork (.fork (leaf 4489725) (leaf 1247920940039705221736103870584)) (leaf 53331750412305)) (.fork (leaf 58384765) (leaf 129207851573347)))) (.fork (.fork (.fork (.fork (leaf 4424105) (leaf 945862961526514563876414799934)) (leaf 470758843163)) (.fork (leaf 56924943) (leaf 112713163448397))) (.fork (.fork (leaf 53205321) (leaf 66526963769417)) (.fork (leaf 51004375112) (leaf 136905372803273))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 138005018271867)) (leaf 54628696190)) (.fork (leaf 54335955) (leaf 68727060930605))) (.fork (.fork (.fork (leaf 4456847) (leaf 1049843277800703140339202981928)) (leaf 476933612333)) (.fork (leaf 57645927) (leaf 120409073868827)))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 812149115899509319876720771140)) (leaf 457201197817)) (.fork (leaf 55990941) (leaf 99517413531813))) (.fork (.fork (leaf 4538825) (leaf 57731273482311)) (.fork (leaf 42951385169) (leaf 132505178579145))))) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 140203907735727)) (leaf 448207512287)) (.fork (leaf 55253571) (leaf 85221748859011))) (.fork (.fork (.fork (leaf 4489633) (leaf 1228113899115946189564484649072)) (leaf 52228882915343)) (.fork (leaf 58384725) (leaf 127008827564131)))) (.fork (.fork (.fork (.fork (leaf 4407727) (leaf 931005867666333557035696324664)) (leaf 467537224469)) (.fork (leaf 56728311) (leaf 107212249784323))) (.fork (.fork (leaf 5218911) (leaf 65427854778423)) (.fork (leaf 49796268086) (leaf 136903762026649)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 139104664461493)) (leaf 440556167885)) (.fork (leaf 54860307) (leaf 72018749857795))) (.fork (.fork (.fork (leaf 4473241) (leaf 1129071441495703231432567619656)) (leaf 26941189365777)) (.fork (leaf 58203051) (leaf 124807791796355)))) (.fork (.fork (.fork (.fork (leaf 4292961) (leaf 871577492225609516479488327712)) (leaf 463241732871)) (.fork (leaf 56351433) (leaf 106113677861009))) (.fork (.fork (leaf 4563499) (leaf 62128917192721)) (.fork (leaf 46574649350) (leaf 133606032564323))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 653673446877058986333161201670)) (leaf 454248047345)) (.fork (leaf 55630449) (leaf 95115071168557))) (.fork (.fork (.fork (leaf 4506057) (leaf 1257824460501553204927940493436)) (leaf 53332689936415)) (.fork (leaf 38521659407) (leaf 130306155323469)))) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 990414902064831194602836918288)) (leaf 473577759523)) (.fork (leaf 57252663) (leaf 114912858317001))) (.fork (.fork (leaf 53582199) (leaf 66528037642343)) (.fork (leaf 52212482138) (leaf 138001394393243))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 138003542139035)) (leaf 53286355050)) (.fork (leaf 53959077) (leaf 66528440279127))) (.fork (.fork (.fork (leaf 4440501) (leaf 1010224360840220446634527490072)) (leaf 473980461859)) (.fork (leaf 57432909) (leaf 119311307448473)))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 732911281978543932467369525284)) (leaf 455590388467)) (.fork (leaf 55794309) (leaf 97318389293101))) (.fork (.fork (leaf 4522421) (leaf 56628540153895)) (.fork (leaf 40266702889) (leaf 131404458745903))))) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 139105067032699)) (leaf 443643552467)) (.fork (leaf 55040553) (leaf 72022507954179))) (.fork (.fork (.fork (leaf 4473289) (leaf 1158778375661147563935220793428)) (leaf 37933755179011)) (.fork (leaf 58384657) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 4325729) (leaf 911196409186092210183895384112)) (leaf 464718308107)) (.fork (leaf 56515293) (leaf 106114751783085))) (.fork (.fork (leaf 5014110) (leaf 62129454243881)) (.fork (leaf 47380054034) (leaf 134702859460661)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 138005018599635)) (leaf 435992208065)) (.fork (leaf 54516201) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 4456897) (leaf 1064700371882249584611865772078)) (leaf 7147429601283)) (.fork (leaf 57842559) (leaf 124801751244899)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 827006209981051255601953816590)) (leaf 460154348287)) (.fork (leaf 56154801) (leaf 102814740275227))) (.fork (.fork (leaf 4555177) (leaf 61029942616163)) (.fork (leaf 43756789853) (leaf 132506789388457))))) (.fork (.fork (.fork (.fork (.fork (leaf 681) (leaf 140204578398331)) (leaf 452503003883)) (.fork (leaf 55433817) (leaf 87421576536091))) (.fork (.fork (.fork (leaf 4489713) (leaf 1238016210762704572061983604852)) (leaf 53331750395921)) (.fork (leaf 58384761) (leaf 129207851311203)))) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 940910596906454227163330347068)) (leaf 470624609051)) (.fork (leaf 56908557) (leaf 112711552868493))) (.fork (.fork (leaf 53188935) (leaf 65427989127267)) (.fork (leaf 50601672770) (leaf 136905372803241))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 138004750229731)) (leaf 54494462076)) (.fork (leaf 54319569) (leaf 68726792233005))) (.fork (.fork (.fork (leaf 4440565) (leaf 1049828770395719859609753681960)) (leaf 476799378221)) (.fork (leaf 57629541) (leaf 120406926319643)))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 767577834835439091427274178582)) (leaf 457066963705)) (.fork (leaf 55974555) (leaf 98416693764227))) (.fork (.fork (leaf 4538779) (leaf 57730333745161)) (.fork (leaf 42686259806) (leaf 132505178579089))))) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 140200686117047)) (leaf 448073278175)) (.fork (leaf 55237185) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 4489627) (leaf 1198399711211152762293703704676)) (leaf 47832447049751)) (.fork (leaf 58384719) (leaf 125909316690019)))) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 931005867666333555936184696888)) (leaf 466329117457)) (.fork (leaf 56711925) (leaf 107211712913411))) (.fork (.fork (leaf 5218380) (leaf 62129856897103)) (.fork (leaf 49259331630) (leaf 136903761928345)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 577) (leaf 139104127393965)) (leaf 440421933773)) (.fork (leaf 54712833) (leaf 69827109511271))) (.fork (.fork (.fork (leaf 4473219) (leaf 1129071441200555326253214793800)) (leaf 25840603766799)) (.fork (leaf 58186665) (leaf 124806046703747)))) (.fork (.fork (.fork (.fork (leaf 4292895) (leaf 871577492225609516479219892256)) (leaf 463107498759)) (.fork (leaf 56335047) (leaf 103915996946493))) (.fork (.fork (leaf 4555259) (leaf 62127843418185)) (.fork (leaf 45636067449) (leaf 133605898084451))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 140204713140347)) (leaf 454113813233)) (.fork (leaf 55614063) (leaf 95115071037483))) (.fork (.fork (.fork (leaf 4506025) (leaf 1252872095844639916863203786938)) (leaf 53332555800661)) (.fork (leaf 38118957065) (leaf 130304812884013)))) (.fork (.fork (.fork (.fork (leaf 4424177) (leaf 990405230067978467210733617168)) (leaf 472369652513)) (.fork (leaf 57105189) (leaf 114912858316945))) (.fork (.fork (leaf 53565813) (leaf 66527500755017)) (.fork (leaf 51944013910) (leaf 138001260044443)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 138004481663099)) (leaf 53823291506)) (.fork (leaf 54139323) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4440533) (leaf 1015176725534081272640691126410)) (leaf 475322802985)) (.fork (leaf 57465681) (leaf 119311441764505)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 742796666782183246296282071052)) (leaf 455858856691)) (.fork (leaf 55827081) (leaf 97318390292525))) (.fork (.fork (leaf 4530727) (leaf 56630151028807)) (.fork (leaf 42548682827) (leaf 132503030833321))))) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 139105067229307)) (leaf 445120127705)) (.fork (leaf 55073325) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 4473337) (leaf 1158785629363652716749034520660)) (leaf 40134925950981)) (.fork (leaf 58384685) (leaf 125908377247941)))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 911196409186092210184164016176)) (leaf 466060649233)) (.fork (leaf 56548065) (leaf 106115557138605))) (.fork (.fork (leaf 5021748) (leaf 62129722466349)) (.fork (leaf 48453926946) (leaf 134705812644067)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 138005287166179)) (leaf 437468783299)) (.fork (leaf 54680061) (leaf 69826572574823))) (.fork (.fork (.fork (leaf 4456945) (leaf 1109271653573446052925511303232)) (leaf 18144022454287)) (.fork (leaf 58022805) (leaf 124805644050563)))) (.fork (.fork (.fork (.fork (leaf 4276567) (leaf 846815668756404478836625424406)) (leaf 461630923525)) (.fork (leaf 56187573) (leaf 103915728511021))) (.fork (.fork (leaf 4555189) (leaf 62125695672361)) (.fork (leaf 44964896879) (leaf 132507057627309))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 140204578791547)) (leaf 452771472107)) (.fork (leaf 55581291) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 4497955) (leaf 1247920940039705221737177612408)) (leaf 53332287332425)) (.fork (leaf 58384767) (leaf 129207986053219)))) (.fork (.fork (.fork (.fork (leaf 4424109) (leaf 955748349207967563039883952259)) (leaf 470893077275)) (.fork (leaf 57072417) (leaf 114912723574861))) (.fork (.fork (leaf 53385567) (leaf 66526963769429)) (.fork (leaf 51407077454) (leaf 136905641205941))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 138005018534011)) (leaf 434381398715)) (.fork (leaf 54352341) (leaf 68727329169461))) (.fork (.fork (.fork (leaf 4456857) (leaf 1049843277800734667185862017064)) (leaf 478275953455)) (.fork (leaf 57662313) (leaf 121510330736837)))) (.fork (.fork (.fork (.fork (leaf 4260113) (leaf 817101480593356630685620125706)) (leaf 457335431929)) (.fork (leaf 56007327) (leaf 101716973658265))) (.fork (.fork (leaf 4538829) (leaf 61029808201775)) (.fork (leaf 43219853397) (leaf 132505178595533))))) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 140203907735759)) (leaf 451026428647)) (.fork (leaf 55401045) (leaf 85222151577731))) (.fork (.fork (.fork (leaf 4489645) (leaf 1228113899115955196763739390064)) (leaf 52232641437727)) (.fork (leaf 58384737) (leaf 128108474212521)))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 931005867666333557036501631032)) (leaf 467671458581)) (.fork (leaf 56875785) (leaf 107213323526147))) (.fork (.fork (leaf 52822711) (leaf 65427854876711)) (.fork (leaf 50064736314) (leaf 136903762043033)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 601) (leaf 139104933028021)) (leaf 440690401997)) (.fork (leaf 54876693) (leaf 72019286728707))) (.fork (.fork (.fork (leaf 4473257) (leaf 1129071441495734758279226654792)) (leaf 26941189365801)) (.fork (leaf 58219437) (leaf 124807926014083)))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 871577492225609516479488393248)) (leaf 464449839883)) (.fork (leaf 56367819) (leaf 106114751766673))) (.fork (.fork (leaf 4972590) (leaf 62128917192777)) (.fork (leaf 46843117578) (leaf 133606435217507))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 673482905652448238364382052364)) (leaf 454382281457)) (.fork (leaf 55646835) (leaf 96218475782191))) (.fork (.fork (leaf 4506085) (leaf 53332690001951)) (.fork (leaf 38655893521) (leaf 130307497500845)))) (.fork (.fork (.fork (.fork (leaf 4440475) (leaf 990414902064898750246514917392)) (leaf 473711993635)) (.fork (leaf 57269049) (leaf 116008879808643))) (.fork (.fork (leaf 53598585) (leaf 66528305913909)) (.fork (leaf 52615184480) (leaf 138001528610971))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h ori sub fit),(bLLLLR h ori sub fit)⟩,⟨(bLLLRL h ori sub fit),(bLLLRR h ori sub fit)⟩⟩,⟨⟨(bLLRLL h ori sub fit),(bLLRLR h ori sub fit)⟩,⟨(bLLRRL h ori sub fit),(bLLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bLRLLL h ori sub fit),(bLRLLR h ori sub fit)⟩,⟨(bLRLRL h ori sub fit),(bLRLRR h ori sub fit)⟩⟩,⟨⟨(bLRRLL h ori sub fit),(bLRRLR h ori sub fit)⟩,⟨(bLRRRL h ori sub fit),(bLRRRR h ori sub fit)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h ori sub fit),(bRLLLR h ori sub fit)⟩,⟨(bRLLRL h ori sub fit),(bRLLRR h ori sub fit)⟩⟩,⟨⟨(bRLRLL h ori sub fit),(bRLRLR h ori sub fit)⟩,⟨(bRLRRL h ori sub fit),(bRLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bRRLLL h ori sub fit),(bRRLLR h ori sub fit)⟩,⟨(bRRLRL h ori sub fit),(bRRLRR h ori sub fit)⟩⟩,⟨⟨(bRRRLL h ori sub fit),(bRRRLR h ori sub fit)⟩,⟨(bRRRRL h ori sub fit),(bRRRRR h ori sub fit)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr_0 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x5)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_0 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_0).2 = 0x4000000 := by rfl
theorem last_0 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_0 ok_0
set_option maxRecDepth 65536 in
private def pr_1 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x1d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_1 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_1).2 = 0x400000000000000000000000000000000000000 := by rfl
theorem last_1 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400000000000000000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_1 ok_1
set_option maxRecDepth 65536 in
private def pr_2 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x5)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_2 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_2).2 = 0x4000000 := by rfl
theorem last_2 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_2 ok_2
set_option maxRecDepth 65536 in
private def pr_3 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 5 0x3d426681fd04c605940ae8155029a05141228133025a08d409381ef02420d4c08d81e3022a085c11480fd0446040c10e44cd8002002c18f832703ca07a41c5838d03c607bc10b823701fa049c10e81210206046c11181150451132e1948351071207bc0fe823504c604cc0b2824502ba05140aa814c898f00040058015000e004c008831d063e0c84193832907220e4c01081dd03ca07a410380ef01e200d40dc819f03320a0c0c784c301f6086c08084c1040609dc0c0817b02ea131c074817904e205fc1008275077e0ea41d1818d04f6079c1408221032e0a24113819d051a044c0d082910232068c0d781b3036e047c09284c903fa09940b3815f02ae053c0a38247026a13140f78235046e04cc11e8127046209140f88121028a093c1b28367023608b40a6811502aa08a40ae822302ca040c131821d04d603f40ff84cb03c6085c07a8211041e077c1958339099a078415882a503ea0e942678363092201dc04080af00fa026405b80710126029424c81c508520da410684bb03da0c4c18c841d08ea12ac18b83d50409133e00080050526131c07081eb03960a7414d80eb056610fa266c01106ba0d7c24b84910126026404044cb8002002c18e81dd01de0c94265820f03bd13160048015084210cc10583f9041913260048015084610d410583f90419132e00580070026004419383290726005c0f281e9040e00d40dd81b9033e0664141818f0982080c13b818102f605d426380e9065e0cc41a5837f06a60e2c0f781fd046a0994131816704ba09ac0af825903fe055c12a814f028e093c1238135047a08dc0f8812706ca0d9c090811b022a08a41118103043a03f407c8213099607841ae835f0902125c04e80b70161132e00b81bb05620a940fa83a50996120c264808f06fa02640fb80870989132e01484c701ce07441c2838307d607ec0fc820906060bfc23744c98026005c0dd84c701d2120c04780c10132031c04180bd092a0f9c24f44c781ca038a262c02900560ad415e845b08ba0aec0e881d3094607e2260c0010016002400a800700260c84191832706520e440f281e9040e00d426180fb0436040421b8407080a0ed41d983b703fa07bc0f981e70402088411381130232047c0928235026609140a2814d02aa05740b2826302e609c40c08187098206341fc8281041a065c148819c89870004005831d063e077407780f101e603dc10a80f503c6083c19281de8983002400a800700260e4c10380350372067c0cc8283031e061c13b818d04060a042128197051a082a25fc00700260e441c98207006a06e40cf81990506063c1d583b50402080c13882770301) (ReplayFast.packedGroup 3 0x1c009831d063e0c84193832907220e4c0ee81e503d2081c07780350372130410184c702e605b40b3815f02ae053c0a38247026a130c0f383a9066a0cdc10081df03c6083c07a821701fa08740818107044e044c08c811f024a04ac09882430286052c0a9815b02c613140f78235026609140a2814d02aa05740b2816b04c605c40fe826f02fe09d40c68281032e0674146829109911316003801306520e4c103803503721304101838d03fa09840b8826f02fe09d40c68281032e067414682910989130e000800b063a0c7c193832903ba07940f480ef098603ec10d81010442089c0898119023e049426581df041e)) (q (ReplayFast.packedGroup 2 0x3bc01a81b90982080c26381f307560dac1b6836f097e08040ef81e303ce05cc10780f5042e03f410e8103044608a408a811b0242049c09681330276050c0a5815302b6058c26281ef046e04d409e8145029a05540ae816502d6098c0b881fd04de05fc13a818d0502065c0ce828d05221322263c0010016) (ReplayFast.packedGroup 0 0x4005800700260c7418f832106460c9c1948391072607740f281e9040e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_3 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_3).2 = 0x10004000100002000000001001a00004100040080000000010500010089000260 := by rfl
theorem last_3 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10004000100002000000001001a00004100040080000000010500010089000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_3 ok_3
set_option maxRecDepth 65536 in
private def pr_4 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x87a268c00100160c7418f8321064e07740f081e501de0dac1b6836f03be078c0f3820f044a084c0828219043e03fa26fc0010016002400a800700260014008832106460a9c193832907220e4c0f28207006a06e40cf81990506063c26980fd043a040c26f80e9077e0edc1d583a90746080c0f981e704ee088c0c0810d02f6044c0ba8119023e049426883f90992063413d84c705020d0c16b8197051208140ce81a1052206cc1068435086607f40f78265046a059c099815f048a055c0a2814f029a093c0aa81f502ba09641d283d5079a05942568263012e09ac04c81ff0112130c25544c98002002c18e831f064e0ca40ee81e103ca03bc264817302da135c0b381fd02be0e2c1c4838d02ae078c0ef81ef029e083c11a8147042604cc10c84c101fe049c10f8121020a046c1128115021d131e000800b00120054008831d063e0a9c193832903ba07840f2820701de00d40dc819f03320a0c26f80e9031a09ec1408197051206740d08291034a06cc1068435086607f40f78265046a059c099815f048a055c0a2814f029a051c1278155048e07d40ae8259026a08f41d28165046e07c4131812704620d941b3826b024207fc08d822d022a043c1128105043e03fc26184c703c60864109820f03be0cac19c84d8898f002c00380130722005c014802d0376137c07380e9065e0cc41a584950106030c04c80c7011e02fc24184ab03a20e0c1f581d503f20824187846a8987137c07380e907c20fdc1f2820903f20be417b846a89b3001c0098005054e0e4400b802d0376137c07382a109b207ac160844303aa0b8c17c84ab040a082404483cd07d6026404a849e89a300040058009002a0014008831d063e0a9c193832903ba07840f2820701de00d40dc819f03320a0c26f80e701d20a84268818d04f60a040cb819d051a0684148820b034a06bc0db843b0846108420c841d041a07f40f78265046a059c099815f048a055c0a2814f029a051c1278155048e07d40ae8135047a0e940b2823703e2098c093823106ca09ac09081ff023608b418984c3022a078c0878225020a087c07f82190426083c0ef832b0672131c26e84da89bf039407144dd800a00441a182d70922081404083d5079a026404b84ac89b7001c26c81eb062a0b0423a82f308851366003801300220e440168363092202040578099016e024c052849909560da40ea81ed0586110a263c0110042071418881eb06c61264248809301320202261c00b002e0074014802b03760cbc198834b092a020c0508099016e023c05a8483090212f40e881c103a6117a25fc0010016001c009831d063e0c84193839103ba07840f280ef07560dac1b6836f097e08040ef81e303ce05cc265820f02ca084c0ae821902aa03fc0a6821f028a041409e8225026a043c11b8115024e048408d44d18002002c003801306460ca41c88393099205cc0b6816702be055c0a7814709a2050c0a5815302b6058c26181f307560ed41008203099609d40b2817f02ba09bc0aa8171029a09840a281fd027a04d426644c38002002c18e831f06420c9c19481dd03c207940778247026a135c0fe838b07120e3426181e303be07bc0bf820f046e131c109812703ce086409080ff0236087c08a8105021e089226bc0010016001c00983210722098c0b2815d02aa05340a28245026604b409381210236045408784d503ce0ea4267820089ab0004005831d063e0c9c0ee81e103ca03bc26980fd043a040c1128223020a043410f811301fe046408f8125046a07bc1a9835103c6077c10c8213041d134e000800b063a0c7c0ee81e101de03c410880f9042e084c0f1820f064a077a263c00700260ca41c883a9040209bc267817103fa05ac2668165028a05740aa814c89a30004005800700260c84191832907220e4c09d84d10266080c0968275024e05fc090811b022a043c26381e707520dbc10081f304de091c2678171026a07f40b584cd02ca05140ae81550299131e000800b063a0c7c191832703ba07840f280ef098e089409881050486087c0f980ff06d60db40ef81e3041e086410944d18002002c003801306420c8c1da83b303e6079c1218131098d133e000800b000e004c18e831f064e0e4c0ee81e103ca03bc1d98335066e080c0ef81e304ea083c0bf821304de08640b880ff04c2087c0b1810502b604240a9810d0296044c0a181190486047c098812b02491336000800b063a0c7c1908323064e07740f081e501de0e2c1c4838d03c6077c0f7820f046e084c0938219024203fc08d821f022a04140878109044a04340f3811306de04640f9811f048a0494099823489970ca40b5826302e207f413784c302fd1326003801307220e4c0bc827102fe080413a83b70405131e09584c7024a043408f81190225131e000800b063e0c9c0ee81e103ca03bc078821101ee03ec10d81010442088c08581030222087408b80fd023a085c09181e304660d4c0f744c58012005400380130726081c01a81b9033e0664141818f030e09dc0c68203050210940cb828d0415130e0048015000e004c1c98207006a06e421184070416080c1468275032e0a040c644c1865209141238145026a053411b815503de05741c6816504c607f225fc00700260e441c98207006a06e40cf81990506063c1d583b50402080c13882770301) (ReplayFast.packedGroup 4 0xe440f28207006a06e426980fd043a040c26f820109aa133c0f38223021a044c08c811f024a13240c68281032e06741468291041a0fe4262820b0302108c210827103fa07bc0b98263046a0594099815d048a05540a68144899300040058321064e079426980fd043a040c26781e7044604340898119023e04940c381810991133e000800b001200540038013063a0c7c191832706520e441c981dd03c2079410380ef006a06e40cf81990506063c26f820109aa0ecc1b78335066e080c0f981df03c609dc1078181042609c410c817301fe05b410f8167020a057c0848157021a053c08981470232091c08f8135024a133c0fe84cd028a05340aa815d02ca05ac265817107f209bc106817f052209d40ce818d032e0a02267c009002a001c0098391040e00d40dc84df040213542678263031a0594140815d032e05540ce828d029a0a440a2820d048a0fe4099820b046a10840f744d58002002c0048015000e004c18e831f06420c8c193832907220e4c0ee81e103ca081c07780350372067c0cc8283031e137c1008437086a10cc10181fd03de09dc0c0827102e6098c0b2815d02aa05340a2813d026a08dc09381210236045408784d103e6091409984d5046a079c0928335066e047c0ef81e30232083c0898213021a086408480ff020a)) (q (ReplayFast.packedGroup 2 0x43c08a811b0242049c09681330276050c0a5815302b6058c26a81970502063413a817f04de05c40b5826102ca07f40ae838d02aa07bc0a68237028a04f409a44d58002002c0048015064600d40dc84d509a607cc0ce828d052208341fc820b097e10840f744d38002002c0048015000e004c19083270652) (ReplayFast.packedGroup 0 0x4005800700260c8c19483910726081c26f820109a607cc1da84d10406)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_4 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_4).2 = 0x10004000100002000000001001a01004100040080000000010500020089010260 := by rfl
theorem last_4 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10004000100002000000001001a01004100040080000000010500020089010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_4 ok_4
set_option maxRecDepth 65536 in
private def pr_5 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x531)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_5 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_5).2 = 0x20000020220 := by rfl
theorem last_5 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20000020220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_5 ok_5
set_option maxRecDepth 65536 in
private def pr_6 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x136407380e90542134c0f8835d06be0d941b384bf092e0cb403c8093016203140ef807d013202dc063820f00d6020404e80b901ea133423f80f7039a0f2c1bd837901f607d410d81010986042c0888117023a048c094812f026e09240a4815102b20584265816f098a0ea41d9836f098e080410181f307720ef41368277048203ac0be81810496072c13982710296037c0c5817302a60b0414f827f02b606540b1819b03fa121c1318261086605940b8815d04de094c0bf81f704ea0b3c13d84cf040a0fe41718469041a06c414744c58002002c0038013000a004418e831f06420a9c193832907220e4c1b98017004a00340ee81e5040e03bc01a81bb0372067c0cc8283031e136407484d303e20d741af836506ce12fc24b832d00f202c406281df00fa02dc063820f00ce027405c80f5099a11fc07b81e3039a0f2c1bd837901f6085c0fa821b01fa040410e84c30206042c0888117023a048c094812f026e09240a4815102b20584265816f03ce11dc11183ab076a04341008203022609b413b811902fa060408f827304e204940c58173025609fc0b68131032a059c09c819b02be092c0a5815302b6058c262820505c60b5c26881fd04c609840b2817102ba1324129818d03ee0a04175819708c606740d881a089a300441538373002e00940dd84d901d2134c0f8835d06be0d941b38497018a031c05c847f039a0f2c1bd837903ea0e340f78235026604ec126814d04aa07dc175846303620684147828b09a113161948207006a06e40cf8199050609ec13c84c9050205c40cb8261033a0a340fe829109a1134e000800b002a001c0098011063e0c8419182a7064e0ca41d68373002e07740f2820701de03c40798035037606e40cf81990506134c0c6827b0502065c144819d051a068414881a5036206cc262818102f605d426b820507960f141eb84d503c6085407d821b020213440fe826502ce057c0ab814f09b607bc26e832d066a0dac260847d03ce07cc03980c9044201f406e810b00de036408884b1022e102c08e84a902460f5411981f50476093c12244dd8002002c00a801300220c74193833306e6005c00c81dd03ca03bc0dd84d901d2077c243820f00d601fc05580cb01ea01f404c80b701ba085c039807700f6023404d80db01fa11f4258821d037a102c08184dd098e106425d842f085a11e226ec0010016001c0098321072200340f3847704460eac0868201022609c408c8173023e098c0928165046a057411e8155027a05340a244db80120054210843304160fe410644d180120054211843504160fe410644d58002002c003801300220c7419182a7064e0ca41c881dd03ca03bc26c80e906a60e2c1b6832509aa07bc0fe81f303be05cc132820f04e2059c07a820102be03dc1d1815701f6053c10d81010986042c0888117023a048c119823b048a0514127814d03ea05541d284d104ba057226bc0050062136407382a103b20b8c16b84d70885136607280e289af001c00282c105a2037c23380e305ce03ac0e544d1800e004c00882a70722005c01481bb040a0f141ea84ad012e02cc04c80b70112028c255849f07ee07441c2820903f60be4181846c898b002400a800700260e4c10380350372067c0cc8283031e09dc262820307f210dc10644d3830e060426944cf8002002c0048015000e004c0088333075a00b410380350372067c0cc8283031a09ec14081970512067414681a10416069421284230842106c22181d505c60be4102820907960f1426083e9083e12b4196807b012e01f404c806b00de02040418487098e0cbc1a5836d09520e8c24a44d38002002c18e831f06420c8c193832903ba079407780f101e6134c0b9816d02ce057c0ab814f028e13540f1821501f6086c08084cf024a047c08c8113021a134407a820f03be0d441c4833506d607bc0fe81e703e6098c1108165021605740888155022e053408e81450246091411d823289a300040058321064e079410b84c301fa042c10e81110206045c111811d03ce048c26882390251133e000800b06460ca4095823b0276050c0a5815302b6058c2678171099207cc1238245047a051411a814d03de05541c6815d03fa098c0b244d58002002c18e832106460c9c19481dd03ca03bc1a9838b066e0db419281ef03fa079c0f981df04c6083c0b280f502ba03dc0aa80fb029a086c0a28101048a088411d810b04660444091811d022d134e003801307220e4c0bc827102fe080413a83b704051346000800b000e004c191839107260ea41d9836f0402080c0f98275048605fc0a1826f029605c40a984d102c6056a268c32902d609840b281fd02ba0e340aa81ef029a08cc0a282450475133e194816b04c205940fe815d071a05540f7814d046a051409e823c899b002c00b81bb065e0cc424044cb865205a412f816303fa056c1c6815303de052c119824b027204c2264c00700260e441c983ab076a0804101826f04ea05fa263c00b002600441b9839707361242262c009002a001c0098393040e00d40dc819f03320a0c0c7818704ee06341018281084a065c146820a89870004005831f06420c9c0f281070442040c0f3821d066e03f410b81e2898300441b9801703760f2c256847d01b2037406444bf80220dcc00b81bb06ba0d7c1b2836708f6125c05c80c70189) (ReplayFast.packedGroup 3 0xd9c25f8497065a024c06281df0132031c1078081017203d423f80f7039a0f2c1bd837901f607d410d81010986042c0888117023a048c094812f026e09240a4815102b20584265816f098a0ea41d9836f098e080410181f307720ef4136827701d605f40c081cb04e609c406f818b02e60b0414f827f02da06540b3819b02be133421a838d03de08cc0988243049a05340aa825502ba07dc0b282cf02d605c4137817f04ea09ec267820507f20b8c234820d03620a3a266c0010016002400a800700260014008831d06460a9c193832906660e441c98373002e00940ee81e5040e03bc01a81bb0372067c0cc8283031e)) (q (ReplayFast.packedGroup 1 0x4c0028011063a0c8c153832707220e4c1b98017004a07740f2820701de00d40dd81b9033e0664141818f09b2039c07482a109a607c41ae835f06ca) (ReplayFast.packedGroup 0 0x2002c0048015000e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_6 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_6).2 = 0x10004000000002000000001001a02004100040080000000010500020089010260 := by rfl
theorem last_6 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10004000000002000000001001a02004100040080000000010500020089010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_6 ok_6
set_option maxRecDepth 65536 in
private def pr_7 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x531)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_7 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_7).2 = 0x20000020220 := by rfl
theorem last_7 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20000020220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_7 ok_7
set_option maxRecDepth 65536 in
private def pr_8 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x9340a581f502a60e141c183eb02b6095c0fc816304b609840fd817104d205dc0ff817d057e060c0c4827d09be014402e81af09a6014c02f81a104fe013402c818b08aa135c1398309050a080c14584250415137e19984db08be116c15c82a901d6072c06f80e106d207b416282ab05da1104225805b00be0152269c05d035e017c0d08059033a0a1c26b44cb8002002c0048015000e004c002831f06460c9c1c88393003a079410380350372136c074834f084610d4203838b0406078c2608275042e08040bf80fd04de08740b8810302d6041c0b2810b02ba04440aa8117029a04740a28123027a08cc265813103e2125c0e084d307360dbc0f98243028609340a581f502a6056c0b1816902de099c13681ff02fa09cc0c5827f032a066c26f820b051a0a2c0cb81a105220a040d8820d04f21384272820505aa138a272c03103b20f3425644e3840a0c5c16e846289c3001400883d70772081416a831705ba119226fc009002a00140088207006a0fe4106828f0522068c0d781b1033a065c140827909be0f5c1dc820505aa0b7423044df800200140088293004a136c074834d0922137c07581cb01be0a7414d843f05ba0734256820489bf005c01481bb060e0acc1bb837508b2074424f44d38002002c0098321002e0094014800d040e06ec0f3847704460e741cf810d0226046408f8125046a04cc09d8143049a052c0fa815304a6127424d815b03a20e140e6837d02c6096c0fb816903f605bc13382af04da07fc0be845b04e606bc0c581a104fe06540cd828b051e134a26ec0010016002400a80070026004418f832706660e441c9801703ca06ec26d80e701d20d3c1fe836706b207bc0f884d909020cc40f184870982085c203820101fa080c10e8275020605fc083826f021605c4088816b022e059408e815d02460554119814d028a04f426544d9866600740e08488899f00040058011063e0c841918327065207740f280ef01e203cc26d80e9069a0d441c48325066a0dac26781ef03fa078c0f381f306ce098c10a81f102ca03ec0ae821b02aa04040a68221028a042c12281110476045c119812302391356000800b001200540038013000a004418f832106460c9c194839107260eb400b81dd03ca081c07780f101e600d40dd81b9033e0664141818f09b6039c074834d031a09ec14081970512067414681a1052206b40d981b509a613540fe81ef09b20d541dd836708320f8c1ad81f104160fe41068437040609dc0c0817b02ea09940b3815f02ae053c0a384dd065a0c9419a836b03c6079c25481f3042a12ac12380fb074a0e9c11e821b046a04040928221023e042c08c81110226045c086811d0446048c0818233043a08ec07e8245042e05141278211029a07d40aa82a502ba09640f0816503f211f4131830f079609ac10281ff061a0c2423944dd8002002c003801300220c741908323052a0a8c193833307220eb401481dd03ca03bc26d80e701d20d3c1a681df090e083c19b836d097e03d40f384a903e6074407b84ab01f60e9c10d81010442042c0888117023a048c119823b048a05140a6815502ba09640b281f904c60c3c22a826b061207fa26cc00100160044199802909b6039c074834f069a133c243832f06960cdc1b684bf092a13640e883e109ad136e07280e289b3002400a800700260eb420f83f7041612a41fc84370419135e235820889ab002400a84210866082c1fc820c89a7002400a8423086a082c1fc820c899f00040058015000e004c00883ad066a0dac2678409077e12a2262c0050022131419e830509a11336000800b063a0c8419183270652005c0ee81e501de06ec0ef820f01ea133407b832f06620d4c1c5833706da03ec24081ef03fa079c0f9821b04c604040b2822102ba042c0aa8111029a045c0a2811d048a048c0998233046a08ec09281f1023e0d7408c81e10226084c08680f9044603f4081821c89a3002400a8011040e00d40dc819f03320a0c0c6827b0502065c0ce828d03420a4410581b10876109421184210836083426883c7040a0c5c23344d18002002c003801306660eb400b81bb091e01d4048807d013201ac03780810106133c243832f06960cdc1b68495083a12a2267c00b00220cac19c8490899b00040058009002a001c0098011063e0c84191832706660e441c981e503c6130410b820101fa087408181070216044408b811d024604a426481ef090e08cc203820304ea05fc137817102d605940ae8155029a051409e8135046e049c090811b022a043c26581f106ce125c1ae81e10426086407f821f020a0424112810d03ce044c1b7811903e6047c1228125026608d2265c00100160c84191823b047a091411a81f3024a0dbc08f81e70232088c089810c899300040058009002a001c009832106460ca41c983fd07fe10141c68499040607f40f88275047205fc137817104c2058c0ad81530296050c09d8243047607cc095836f024a079c08f82230232044c08644c7865204b411b823d03de04f41c6814503fa0534131815502ca0572261c179098605fa262c001000a0a4c10380350372067c0cc8283031a09ec1408205032e0b9c0ce8447034e0682261c00700260e441c9818704ea06041018271076e0802260c00b000e004c00683ab075211da25fc00b002e06ec19783310905) (q (ReplayFast.packedGroup 5 0x48c2688125023e0464089810d0446040c10e80fd042e078c1a9836d03de07cc119824504751346008832909aa0d840f8812b046a08ec0f7813b071a050c0fe814b04c2054c0b1815a899f000400580070026004418f8323064e0e441c981e509aa0d840f883a907660dbc19b8201040607cc0f18275042e05fc07e826f043a099c0818169020e058c085815b0222054c08b814b023a050c0918243047204a226ec0010016004418f8321064e079426d84d506c20d240f880e1039603ac15882b309ba133c26881eb098605cc0b6816702be055c0a78147027e08fc2638127024208b4089810d0996079c19b81e3042e03f410e8103020e1334088810a899700040058011063e0c8c19381e509aa0d840f882210446042c0818111043a08ac07e811f042e04940f1835306da07bc0f98235048e08f226ec0010016001c009800500220c7419082930726136c07382a109aa0d141a18347069203840e580eb060a0c1c18584dd087e0a6c156845d008a01440238053006e0124222844689bb000400580070026004418e832305260a8c19483930046136c26a834901c2072c0758043009e0184023805300ca00ec025806308a211740e382bd089d1336000800b00220c8426a8361069207c426781eb0456047c092812b047613340f38223021a044c1168121024e1344261817302da131c0b3823f02be04fc0ab814f028d1346002801109b6039c07482a1069e0d3426a83c706860d5c1a480e1039603ac262833b09a11336000800b000e004c008832306520e441c98207006a06e40cf81990506063c26a836103e20ea41d9836f0402080c0f98277048a06040a28271029a05cc0aa816d02ba059c0b2815f04c6055c0fe814f071a051c0f78247047a08d2267c001001200540038013000a00441498329072613541a2834306920a6c21f8043008e00e401e803f08e210c41898311062a11d4177844889ab000400580070026004418e831f064e0e4400b801b03ba079407781bb09b603a41a7834d091e01d4048809f0176034c03e8099016e031c06e806700d601bc0408083011202a405680b10166030406684d5098605cc26781df099a083c0df82a501ea03dc07d821b02021374265835303c6130410b820101fa087408181070992042c09481110246047408b44cb8002002c0048015000e004c008832106460a54151832906660e4c00b801d004200a410381bb09b6039c074834f069a07bc26581fd090e098c197833106960cdc1b684bf02ca125424081e703e607440ae83e10382136411081550932042c0a681c50222051408b8245023a04cc0918235046608bc09882430286) (ReplayFast.packedGroup 4 0x80410181f303be09d4123820f02fe08f4109826f043205c407f84d1043e0494082811f02120464089810c898f00040058011063a0c7c191832703ba079407784d506c207c426d84c302e605b40b3815f02ae053c0a3813f047e131c09381210236045408784cd03c608941118105021a087c08980ff0232086408f8213024a083c0ef835106d607bc0f98235048e08f2266c00100160c84193832903ca130407d821b0202136c261817307160cdc0fe81e704c608840b2810b02ba04440aa8117029a04740a284cd0245136e000800b000e004c0028011063a0c841c98017040e00d40dd81b9033e066414184db01ce03a4150834f069a13541e38343068e0d5c1a480e1039603ac0c6827b098a132c14082050676065c0ce81a10362118423382db05d210f42228041008e00da260c00100160c7418f81dd01de03c407980f7042a03d40f1820f064a077a266c0010016004419184d506c207c41a9836d03de07cc11982450475132e0028011040e00d40dc819f03320a0c26d80e701d20a841a7834d09aa0f1c1a18357069203840e580eb031a09ec2628281040a0cec0cb82d9033a11840d881a0899f00040058011063e0c84191832703ca13541b081f1098609a40b5816502ba05540a68145027a08f426781e70442042c0888117023a))) (q (ReplayFast.packedGroup 2 0x4740a28123048a08ec11944cd80220c9c0f284d5068a130407d821b0202136c26681e1099e13740ff44cd8002002c003801300220c7418f832106460c9c1c8839303ba079407780f109aa0d840f884db098605cc0b6816702be055c0a78147099a078c108821701fa087408184c703ce0ea41d9836f066a) (q (ReplayFast.packedGroup 1 0x3bc26a836103e2130407d821b0202136c2618173099a03d410781df06a20e2419a836b03de07f40f381f304c608840b2810b02ba04440aa8117029a) (ReplayFast.packedGroup 0 0x10016004418e832106460c9c19481dd03ca))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_8 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_8).2 = 0x10004010100002000000002001a00004100040180000000010500010089000260 := by rfl
theorem last_8 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10004010100002000000002001a00004100040180000000010500010089000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_8 ok_8
set_option maxRecDepth 65536 in
private def pr_9 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x664141818f03ce133c26981e3042a03ec10d81010442042c0888117023a048c262839d073e0eac1da836b0402080c0ef8277041e060407a8271042e03f410e8103044604340898119023e049409584cb03de08d4099813b0286052c0a9815b02c605a40b7826d02fa09cc0c5827f099a0d8425f81f103fa08f42118435027a13240a28197029a0a040aa818d02ba131c0b2817102d51336004801500220c9c199801703ca081c0dd84d101d20d3c1a6848f00ea027c069807d016e0374033806b01620334266848703e2108c21a849706ba13240cb82870502063413c84c702e205ac0b2815d02aa05340a2824d027a04d411b81270242046c08a810f044a041410f80ff0432084c0f082a503ea126c24e83cd07d6081417e82088993002400a803503720674146829104160fe410644cb801200540088329002e081c01a81bb03721344074834f069a1084219838d03fa12fc247809f016e02c42658171098e06341408197033a0a34148820b07f2083225fc007000a00441698207006a06e40cf8199050613441b083c706860d240f880e10476072c09d80eb0286052c0a9815b02c609840b88269098e07fc0c6827b050208140cb82e705c2067423281b103411316000800b000a004418e8323064e0ca40ee81e501de13440f984c506c20f1c1a1834903e203840e580eb097e05b40b3815f02ae053c0a38247047a13240f7838d06a207f40ef8263041e059407a815d042e055407e814d043a05140818245044608ec086812b0226049408f811889930004005831d064e0ca40ee81e501de08cc11a823b024a091408f8145023205340898155021a057411181650206098c10e81fd01fa0e2410b81df01ea083a25fc007002600141c982d3040e00d40dc819f03320a0c0c78173097e063413d8281040a065c173819d051a068414881b10992119410182e104ee07fc0c0817b04d513160058015000e004c00883ad002e00340dd84d101d20d3c1a6848f00ea024403e809900ce01bc0408477098a10241df84a889a70004005800700260014008831d06460c9c194839305a607740f2820701de00d40dc819f03320a0c0c784d1065e0cc41a5835307160db419281ef03fa07cc0ef820f01ea03dc07d821b020208840858111022e047409182330262090c0a1814b02a6056c0b1826109a60d841e38343069207c4070823b039609140758145029a05540ae816504c605cc25f818d04f60a04102819705ce067414681a1052206c4264846504060b8413b81ff030205ec13544d38012005400380130022005c00e80210052081c0dd84d101ce03a41a7834d091e01d4048809f017601f404c80b7018e01bc0388083011602c40608495090612041f081d10382134c140818d097e05cc134826303fe059412d815d02aa05340a2824d048a04cc11d823503e2049411784990986047c0e282a5045607d41c1838507d607ec15f84d509ae10941db84b289af00540038013075a134407484a9083a12ea26ac00706660bcc166842b085207b40f582ab0536115c220805700be016a269c00700260eb417980350372067c26880e9032e0a240ce828d03420a440d984c909520fdc23782088993002400a8425086e082c1fc820c899f00040058009002a001c009800500220c74191829505460c9c194839107260eb400b802903ba079410380ef006a06ec0dc819f03320a0c0c784d101ce03a41a7834d07fa0d541dd835707c60d9c20c835903de123c0f88075012202ec03e8099018e019c035806f010a022406084cf06620e2c1b68325090607f40f981df03a2083c07a80f701f6086c08082210216044408b811d024613241228145029a05540ae816504c605cc25f818d0502065c0ce828d03420a4410581ad07f2083421b8203095209dc2558181074e05ec0ba826b04ca07fc0b3825903f20c3c1848454899f00040058009002a001c0098011063e0c8c14a82a3064e0ca41c88393075a07740f2820701de03c407980350372067c0cc8283031e134407380e9069a078c26684cf042a0e240f980fb03fa086c08082210216044408b811d024613241228145029a05540ae816504c605cc25f818d0502065c0ce828d03420a4410581ad07f2083421b8203095209dc25583a503020e9c0bd817504d609940ff816702be09640ab81f9029e0c3c184824f08aa0b2c0fa44d181ca038a267c00100160054009801106660e741d0836b090e133420181f109420d9c0e480e901da038a266c0010016002400a831d064e0ccc00681dd03ca081c07780350372077c2438477041e108c21a80f5042e03f410e8103044604340898119023e049411a823d027a05140a6815502ba05940b58171098e06341408197033a0a34148820b07f20832265c01506520ffc1c6849903fa07c4130823b02c604ec0ad814302a6052a264c01500220ff41b381ef03e208ec11944c7800e004c1c8839307560ed4100820304de09d40bf44c5801600441958339092112fe0c38181097d130e000800b002a004418f8321064e07941b0849709320d741ff81e103de084c11a80f9024a03f408f821d0232040c089810d0212088c08281e7043e0cdc07f821903c5130600a832902b6095c0b1825b03f209840fd838103fa0e1c2018401094d12fe003801307220e4c0bc827102fe080413a83b70405) (ReplayFast.packedGroup 5 0x654122819b0266130c262828b04160fe4106828f035e13340e580eb05660c1c265845d07c20c3c15f84c0899b00040058009002a001c009800500220c7418f832305260c9c19983910726005c00e802503ba079410380ef03761344074834f069a133c1cc83a907660dbc19a8337091a080410181f303be078c03a809f041e01f405b80f500d602c4059821701fa087408181070216044408b811d0246134c0f8836106ce126424b83ff03820d740f784870466108c21a81310992090c0cb81430502052c0c6815304ea056c0bf816304de05a40b8826702de05ac0ff826d02ca05f40ae827302aa062c13c814d04fe05140ca8245033604cc26184c50516082c1fc820d051e068c06f80e1053a0a6c1e1843f05ba07342578204899700040058009002a001c009800500220c7418f8323064e0ccc1c88393002e07740f2820701de06ec26880e701d20d3c1a684cf07320ea41d9836f066a0cdc2468201040607cc0ef81e300ea027c107807d016e03d403580b1042e03f410e8103020e042c0888117023a048c26981f106c20d9c24c83ff03de121c1198423086a04c42648243032e050c140814b031a054c13a815b02fe058c137816904ce05bc0ff826d02fa09cc0c5827f032a066c262828b04160fe4182820d051e06d4185830708e51316000800b00120054003801300220c7418f8323064e0ccc1c8839305a60bcc00b802103ba079410380ef006a06ec26880e9069e0d34267839907520ecc1b78335066e1234100820303e6077c0f18075013e083c03e80b701ea01ac058821701fa087408181070216044408b811d0246134c0f8836106ce12640e283ff03de121c1198423086a04c42648243032e050c140814b031a054c13a815b02fe058c137816904ce07fc0d08291036e0834189847489a700040058009002a001c009831d063e0c8c193832907220e4c0ee81e5040e03bc26783a907660dbc19a83370402080c0f981df03c6083c07a821701fa087408181070216044408b811d024604a411c82430286052c0a9815b02c6134c2108433071a13240fe819704c20a040b8818d04de09d40bf44d38002002c0048015000e004c008831d063e0c8c193833307220e4c00b81dd03ca081c07781bb09a203a41a7834d099e0e641d483b306de0cd419b848d0402080c0f981df03c601d4107807d01ea01ac10b80fd043a040c083810b0222045c08e812303de121c1198423086a08ec2648245032e0514140814d031a055413a815d02fe0594137817102d5133e000800b00120054003801300220c7418f8321064e0ca41c8839303ba079410380ef01e203cc01a81b9033e)) (q (ReplayFast.packedGroup 2 0x1d4048809f041e01f404c80b701ea01ac04380b1042e03f410e8103020e042c0888117023a048c26981f106c20d9c24c849707fe07040f784870466108c21a81310992090c0cb81430502052c0c6815304ea056c0bf816304de05a40b8826702de05ac0ff826d02ca05f40ae827302aa062c0a6827f028a) (q (ReplayFast.packedGroup 1 0xc7418f8323064e0ccc1c88393002e00740ee81e5040e03bc0dd84d101ce03a41a7834d099e0e641d483b306de0cd419b848d0402080c0f981df03c6) (ReplayFast.packedGroup 0 0x800b0012005400380130022))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_9 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_9).2 = 0x10004010100002000000002001a00004100040280000000010500010089000260 := by rfl
theorem last_9 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10004010100002000000002001a00004100040280000000010500010089000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_9 ok_9
set_option maxRecDepth 65536 in
private def pr_10 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x49c090811b022a043c1128105043e03fc10c84e303e20d9c26280fd043a040c111810d0226046408f8125046a07bc210843309a51316000800b000a004418e8293005607740778217099203d410781df06560ce41b884c70922078406a82d505620b7406e84c5087e033c25082ad03a61172271c23b09c513ae0048015084610d426944e98002001c15182df05ea11b4178844c89cf002400a800700260e441038425086e0edc2698201032e09c41408181031a061a270c009002a001c009800500220e441c9820706c20d141a1834903e2038407181cb01d6138c11d813b0286052c0a9815b02c613840b9817902fe13141018425086e0edc2698201032e09c41408181031a061a270c0010016002400a800700260c8c1948391072605b426e816703de057c0ab814f028e04fc11f84e103c20a9427281f3048a0514127814d03ea05541d7815d0402059413184d703fa101c10144e5800e004c1c8839307560ed426c82010406043426b811302ca04640ae811f02aa04940a68235028a04f411e44e38002002c0038013063a0c84191832707220e4c0ee81e501de04ac092811f0232044c08684d9097e07cc0f383a907660cd4100820303be083c07a821701fa087408181070216044408b811d024604a4119823903de090c267814302c6052c0ad815289c30004005831d064e07740f280ef01e2084410b80fd043a040c083810b0222045c08e812309c208ec0958233024a07bc08f83510232077c089820f021a084c0848219020a087c07f44e18002002c18e832106460c9c0ee81e501de04ec0a1814b02a6056c0b184dd03de08dc09381210236045408784df03e60dac1b781df03ce083c1128213020a086410f80fe89bf00040058009002a001c009832106520e441c98247048a08f40a28235029a04940aa811f02ba04640b2811304c604340fe8223080e079c10183a909ae080226ec0010016002400a800700260c8c1948391072610141c6820303fa133c131820102ca0eac0ae81f302aa09140a6814489ab0004005831d063e0c8419381dd03ca03bc26a812b04660494091811f023a046408b81130222043408584bf020e079c0818335066e08740ef81e301fa083c10b80f489ab00040058011063e0c8c193832903ba079407780f109aa0d841a2834903e207840f5823f0476084411b8127024208b4089810d09b207cc1238245047a051411a814d024a055408f815d045605940888263021607f4083838b0206078c10e80fd042d1356000800b063a0c7c1908323064e07740f280ef09aa08d4092811f0232044c0868109020a087c07f84d903e6136c0f18337064a132c0f381df03c2088c10781030426087407e80f889b70004005800700260c74190832707220e4c00b81dd03ca03bc0dd821909b603f410e81030446079c1cc83a907660cd424582010406077c04f84d7041e02dc0b28213016205740f084cd02aa07c40a6823b028a091226dc0010016004418e8329002e077407781bb0992085c0f080f506e6083c0ef832d071207f4131816502ba05540a68145048a08ec0f884cd06ba031423d80c701711366000800b063a0c7c190832703ba0794077836b06da0dbc0ef81e303ce083c11180f50206085c10e80fc89ab000400580070026004418e831f06420c9c1c8839303ba0794077813309a20eac1da836b06da0dbc100820303be078c0f3820f01ea085c07e821d0206088c086811309ae05940ae8155029a051409e8135047a08dc0f8812706ce048426a44d780120054194820702d6098c0b881fd04de108c21a817f09a609d40cb8281031913560088327002e07940dd811b045a04540f5810f044a041410f80ff0432084c0f08373099a0d7405880c5016e031c04f80b9091611ec23f8341077a131a269c009002a00d40dc819d051a0a4410583f904191346000800b001200540038013063a0c7c191832907220e4c0ee820701de00d40dc81f3048e091409a823d028a08dc0f8814d024e0554090815d0236059408a816b04c6043c0b881fd084610d4203838b0712080c0f181df041e13441d4820104de05fc13a818d0502065c0ce828d0522082c1fc820c89a300040058321064e00340f281e708ee0894033810500fa087c03c80ff099a086410981e0899f002400a8329040e00d40dc842108660e340fe826102e209bc0bf8275031a0a040cb819d051a0a4410583f904191336008836706ba125a265c001001600441918329002e06ec197833107160db40fe81f304c605940ae8155029a0514122823b03e20d9c1ae8497090202c405b809c89930004005831d063e077407780f10422084c10b820f03c60c940ef44c780220dcc1ae8491092e020404c8092898b00140188207006a06e40cf81990506063c13b8275030206340bd84c3050209ac0ec82e7032e07fc0ce82e1034206c423044bf8002002c18e831f064e07740f280ef0446040c10e80fd097e078c1a9832503de077c119820f024603d408e80f7022e03ec088821b0216088408044c3800e004c1c88393040e00d40dc819f03320a0c0bc827102fe08041e983b7040a080c13d82748983002400a8035084610d4105820d05220a2a25fc00100160c7419381dd03ca03bc07880f3042a085c07d80f50436083c08081df04420d4408581ef022208cc08b81230239) (q (ReplayFast.packedGroup 5 0x4005832306520e241b581fd03e6098c1228165028a05740aa814c89b300040058009002a001c00983230652101c1da81fd03e6098c1228165028a05740aa814c899f00040058009002a001c0098005063a0c841918293064e0ca41c88393003607740f2820701de04b409381210236045408784cf03de08d4092811f0232044c086810909b204140f9821f01fe086426d81bf054a12fc09882430286052c0a9815b02c605a40b784ef03ce088c081821d01fa085c07a820f03be0e240fe826304c205940b8815d02aa053412681f5075e0f44100826f02fe06140c5827f032a066c2638203084a10dc27384ed09a609a40d181b1032e07fc14082b104f2081416a82dd087e118414d82e701be03ac0e580e2898f002400a8005040e00d40dc819f03320a0c0c7827704ea06040c6827b04e20a041028269032e0b540ff819d051a0b740d082910362118c2308317061a083421d820a89df00040058009002a001c009800506660e441c98017040e06ec1cc83a907660cd419b848b0402080c03a84d704da01f40b2817d00d60574139848702aa062c211843509d6053413f8197049a065414081f5033613b40c6827907a206c413a820502fe0b54137826703fe0b742318461062e0c3426044bf8002002c18e8321064e07740f280ef046612fc09181e7023a0cd408b81df0222083c08580f5020e085c081821d01f9136e000800b00260c74190801703ba03bc0dd84db097e079c1cc83350916077c04f820f016e084c05884cd03c1133e000800b001200540038013000a004418e8321064e0ca41c88393002e009400681dd03ca081c07781bb07fe10842198405071a0fec1a983510932134c10181fd03be01e405880c5032e083c03e80b7018e0a04033806d013e02e40c6848b04ea0e640bf81e708ee08941d584d9020a0804086821f099e09bc08980ff02c60464116821902b6047c1098153024a052c095813102720504125814902a209440ac816104be05bc133826d03fe05f4139818b04f209fc0ca819b09da068c0d884ef03c20dcc1ae84c708fe0f5c1dc81cd06f6081423482eb03ed13be00080050526006400d802f037e0a9415881f507a2081416a82dd08c610fc0eb82e9037a124c0f544ed801200540d0828f051608341fc820a898b00040058009002a001c009801106420c8c193832907220e4c0f28207006a06e40cf81990506063c0b9817902fe139c101827704ea06040c6817b04e2130c140817504d608040cb828903fe0f041f883af07560ea41d8819d041207cc0f381a1034606a40d781b309d207d427581fd04ca059c0af8157029e093c1228133025a) (ReplayFast.packedGroup 4 0x44c08682230206087407e80f90992078415284c703ea080c1d783d1084a10dc273820109a609a4137819703fe05fc14082b1030a09e40c5820504fe0b7416a8195033613b40d181b1087e118414d82e701be03ac0e580e289c30004005831d06460c9c0ee81e501de1384262816d02ce057c0ab814f028e04fc26781f109c604ec26d814303be052c107815301ea056c10b816301fa137410e81ef0206139426f81f2899f000400580070026004418e8321064e0ccc1c88393002e00640ee81e501de06ec1b384cf026604ec0a1814b02a6056c0b1816909ba05bc0f784d90406136c0ef820f09d613441d5836f0402079c26b816502ba05540a68145027a04d411b81270242046c08a810f044a041410f80ff0432084c0f08373099a0d7403c80b1018a01f405b80c700d2027c05c848b08f611fc0de837b08f20cfc06f84d501c603ac0e544eb8002002c0048015000e004c19183290722081c15284c703fa108c21a84eb032e0a040c6827502fe130410083af075607d40f9824f04891306002820709ae09b4137816502fa099c0ae827303fe05540c58279029a09fc126819503ea066c27683d10362081416a82dd08c6118418b830d0981131e00380130722098c130816502e205740aa814d049a07d41d783d10402131c0bf826e89b7))) (q (ReplayFast.packedGroup 3 0xd3427081e3065e0cc41a5835307160cdc1b6832503de07f40f381f303be083c07a80f701f6086c08082210216044408b811d024608cc09882430286052c0a9815b02c609840b884cb02e605e4273817f040609dc13a8181031a05ec13884c3050205d41358201032e0a2413281ff07ce0fc41d7819d0412059c0d0829102be06a40d9815709d2053c0fa824f048a04cc11d823503e208bc1b08367092a020c04c808f0126120c24c81d108da0c6c180820d085607b2265c001001200540038013000a0044149832707220e4c0f2820704c605940ae8155029a05141268245026608ec11a81f1024a0d8408f84cb0232) (q (ReplayFast.packedGroup 1 0xd3c27044cb81ca038a270c0010016001c0098011063a0c7c1908323064e0ca41c88393002e00a40ee81e5040e03bc01a81bb0372067c0cc8283031e) (ReplayFast.packedGroup 0 0x4cb01d2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_10 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_10).2 = 0x10004020100002000000002001a00004100040180000000010500010089000260 := by rfl
theorem last_10 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10004020100002000000002001a00004100040180000000010500010089000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_10 ok_10
set_option maxRecDepth 65536 in
private def pr_11 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x2d03a9)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_11 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_11).2 = 0x20000000000000000000000000000000200000000000000000000000000 := by rfl
theorem last_11 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20000000000000000000000000000000200000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_11 ok_11
set_option maxRecDepth 65536 in
private def pr_12 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x1f0385)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_12 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_12).2 = 0x2000000000000000000000000000000020000000000 := by rfl
theorem last_12 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_12 ok_12
set_option maxRecDepth 65536 in
private def pr_13 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x383950025)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_13 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_13).2 = 0x80080000000000000000000000000 := by rfl
theorem last_13 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80080000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_13 ok_13
set_option maxRecDepth 65536 in
private def pr_14 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x7bc0f981fd0402080c01a84bf01f6086c08082210216044408b811d024608cc09882430286052c0a9815b02c609840b8826f02fe09d40c68191032a13040cb8193031e09dc0c0827102e6098c0b2815d02aa05340a28245047607c426280e701d20d941b384c9036a126424b81c50382130c268820d05220a2c1058305061e0c3423944d18002002c00480150006003c003801306420c8c193832907220e4c1ee83df07b60f6421c840f081a07940f381ef03e607f41008203097e03ec10d81010442042c0888117023a048c11981310486050c0a5815302b6058c13084c1032e064c0c78277030209c40b9826904c607fc0b2815d02aa05340a28245026608ec11a81f1045e131426481af036e0c4c18b845d08ea0b8418c80eb03da072c1b480e0898700040058009002a000c007800700260c84191832706520e441c983dd07be0f6c1ec84270872103c20681e503ce07bc0f981fd0402080c01a84bf01f6086c08082210216044408b811d024608cc09882430286052c0a9815b02c609840b8826f02fe09d40c68191032a13040cb8193031e09dc0c0827102e609a413181ff02ca05740aa814d028a0914099823b046a07c411784c5099206dc18482b9041603ac14581cb0522037c070820d05d20da41898475063207b2267c0010016002400a8003001e001c009832106460c9c194839107260f741ef83db07b2103c206803303ca079c0f781f303fa080410184bf01f6086c08082210216044408b811d024608cc09882430286052c0a9815b02c6098426081970326063c13b818104e209a40ff84c501ce13240d981db05ee0bfc17e846a899700040058009002a000c0078007002600441908323064e0ca41c8839307ba0f7c1ed83d9081e103401881e503ce07bc0f981fd0402080c25f80fb04360404110810b0222045c08e8123046613040cb8193031e09dc0c0827102e6098c0b2815d02aa05340a28245047607c40ec83d70792132a263c0010016002400a8003001e001c0098011063e0c84191832706520e441c983dd07be0f6c1ec84150822103c206801703ba07940f381ef03e607f4100820301de03c40dd84bf01f6086c08082210216044408b811d024608cc26081970326063c13b818104e205cc131816502ba05540a68145048a04cc11d823503e2049408f81190226043411382230206087407e84c501d20d941b38381098e021c068809901ba023c06b8485090612541ae8331069a078c0f48217053208440f044cb8002002c00480150006003c003801306420c8c193832907220e4c1ee83df07b60f64207840d006607940f381ef03e607f41008203097e03ec10d81010442042c0888117023a048c1198131048613040cb8193031e09dc0c0827102e6098c0b2815d02aa053412684c501ce13240d984cd0996133c0fa84c303b60bfc23782f308d5133e000800b00120054001800f000e004c1908323064e0ca41c8839307ba0f7c1ed83d9081e103401981e503ce07bc0f981fd0402080c25f80fb0436040411084c1032e064c0c78277030209c40b9826302ca05740aa814d028a09140998235024a047c08c8113044e131407384c903660a9c0f484cf03b60bfc17d846a899f00040058009002a000c007800700260c84191832706520e441c983dd07be0f6c1ec8415082e103c20681e503ce07bc0f981fd0402080c25f80fb04360404110810b0222045c08e8123046604c412181430296054c0ad816304c205c4137817f04ea06340c884c1032e0a1c0c9818f04ee0604138817304c605940ae8155029a0514122823b03e213140748365041212d41f980a7095a02dc05944cd8002002c00480150006003c003801306420c8c151832706520e441c983dd07be0f6c1ec840f081a00940f281e703de07cc0fe8201040612fc07d821b020208840858111022e047409182330262090c0a1814b02a6056c0b182610982065c0c9818f04ee0604138817304d2098c0ff816502ba0554129814d049a13240d481ab035e07341e783cd03ee07d415e82c7056e116c226829705a6114a265c0010016002400a8003001e001c009832106460c9c194839107260f741ef83db07b2103c20681e503ce07bc0f981fd0402080c25f80fb04360404110810b0222045c08e8123046604c412181430296054c0ad816304c213040cb8193031e09dc0c0827102e609a413181ff02ca05740aa814d049a0adc17b84c303e91326000800b00120054001800f000e004c1908323064e0ca41c8839307ba0f7c1ed83d9084e10e4207840d03ca079c0f781f303fa080410184bf01f6086c08082210216044408b811d024608cc09882430286052c0a9815b02c609840b8826f02fe09d40c68191032a066c0d0828f051608341fc820a898f005400984150826009c26280e9039e0e04252838f094d131607280e2898700040058009002a000c007800700260c84191832706520e441c983dd07be0f6c1ec8415082e103c20681e503ce07bc0f981fd0402080c25f80fb04360404110810b0222045c08e8123046604c412181430296054c0ad816304c205c4137817f04ea06340c884c1050e08241fa84ad097202cc05b80a68983002400a8427087200d40dc819d051a0a4410583f9041912fe000800b063a0c7c0ee80ef01e203cc07b821501ea078c107832503bd) (q (ReplayFast.packedGroup 5 0x5fc13a84c1032e064c0c7827b04ee0604138817304c605940ae825702aa05340a2824d048a04cc11d823503e2049408f81190226089c26280e906ca131c265820507ae0f2426781f9099a13240ed83eb03ea0a9c0f483f3095a12dc05980b7014d1326000800b00120054001800f000e004c1908323064e0ca41c8839307ba0f7c1ed83d9081e103401481e503ce07bc0f981fd0402080c25f80fb04360404110810b0222045c08e8123046604c412181430296054c0ad816304c205c4137817f04ea06340c884c1032e0a1c0c9818f04ee0604138817304c6059412b84c501ce13240d984c703a2133c0fc820905fe11ac179846e899f00040058009002a000c007800700260c84191832706520e441c983dd07be0f6c1ec840f081a00a40f281e703de07cc0fe8201040612fc07d821b020208840858111022e047409182330262090c0a1814b02a6056c0b1826102e209bc0bf8275031a06442608197050e064c0c78277030209c40b9826302ca096c0ae8155029a093426481b3098e07441c383ed070607ec10481f506060bec23644cb8002002c00480150006003c003801306420c8c193832907220e4c1ee83df07b60f64207840d005207940f381ef03e607f41008203097e03ec10d81010442042c0888117023a048c11981310486050c0a5815302b6058c130817104de05fc13a818d032213040cb82870326063c13b818104e205cc131816504b6095c26481b3098e0744265820905fa133c23681f906060e1c0fd44cb8002002c00480150006003c003801306420c8c151832706520e441c983dd07be0f6c1ec840f081a00a40f281e703de07cc0fe8201040612fc07d821b020208840858111022e047409182330262090c0a1814b02a6056c0b182610982065c0c9818f04ee0604138817304d2098c0ff816504b605740aa814d049a13240d484c703a20fbc1f581fb03ea0b2416f82e50899131e000800b00120054001800f000e004c002801106420c8c193832907220e4c1ee83df07b60f6420a8417081e10340f281e703de07cc0fe8201040612fc07d821b020208840858111022e047409182330262090c0a1814b02a6056c0b1826102e209bc0bf8275031a06442608197050e064c0c7827b04ee0604138817304c605940ae825702aa05340a28245026608ec11a81f1024a047c08c822b0226089c26280e701d20a841b284c9034a131c0fc84cb040a133c10484b5014e02dc05884c306860d8c1b081eb03d20b8c1608442898700040058009002a000c007800700260014008832106460c9c194839107260f741ef83db07b2109c21c840f081a007401081e503ce) (ReplayFast.packedGroup 2 0x40058009002a000c0078007002600441908323064e0ca41c8839307ba0f7c1ed83d9082a105c207840d006607940f381ef03e607f41008203097e03ec10d81010442042c0888117023a048c11981310486050c0a5815302b6058c130817104de)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_14 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_14).2 = 0x10008000100002000000000001200004100000080000000010500000081000260 := by rfl
theorem last_14 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10008000100002000000000001200004100000080000000010500000081000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_14 ok_14
set_option maxRecDepth 65536 in
private def pr_15 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x383950025)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_15 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_15).2 = 0x80080000000000000000000000000 := by rfl
theorem last_15 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80080000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_15 ok_15
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
private theorem unit_pin {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have b128 : plus l z d 128 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 128 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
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
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
  have b13 : plus l z d 13 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 12 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit_pin (f:=total l z d) (x:=slot 12 0) (portPin (p:=z) (d:=d) (t:=l) hp 12 0 ins (by decide))
  have b77 : plus l z d 77 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 12 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit_pin (f:=total l z d) (x:=slot 12 1) (portPin (p:=z) (d:=d) (t:=l) hp 12 1 ins (by decide))
  by_cases h_121 : (∃ i,(z i).2.val=56 ∧ (z i).1≠(z 0).1)
  ·
    have b121 : plus l z d 121 = true := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 121 = true ↔ (∃ i,(z i).2.val=56 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 56 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact eq.mpr (h_121)
    by_cases h_57 : (∃ i,(z i).2.val=56 ∧ (z i).1=(z 0).1)
    ·
      have b57 : plus l z d 57 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 57 = true ↔ (∃ i,(z i).2.val=56 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 56 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_57)
      exact peel_all [103,115] _ (Reuse27.last_15 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b51,b57]) rfl
    ·
      have b57 : plus l z d 57 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 57 = true ↔ (∃ i,(z i).2.val=56 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 56 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_57) (eq.mp a))
      exact peel_all [5,6,9,24,31,56,58,64,103,128,134,153,156,205,224,243,256] _ (Reuse27.last_14 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b15,b28,b29,b32,b51,b64,b67,b76,b78,b102,b112,b121,b128]) rfl
  ·
    have b121 : plus l z d 121 = false := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 121 = true ↔ (∃ i,(z i).2.val=56 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 56 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact Bool.eq_false_iff.mpr (fun a => (h_121) (eq.mp a))
    by_cases h_57 : (∃ i,(z i).2.val=56 ∧ (z i).1=(z 0).1)
    ·
      have b57 : plus l z d 57 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 57 = true ↔ (∃ i,(z i).2.val=56 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 56 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_57)
      exact peel_all [103,115] _ (Reuse27.last_13 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b51,b57]) rfl
    ·
      have b57 : plus l z d 57 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 57 = true ↔ (∃ i,(z i).2.val=56 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 56 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_57) (eq.mp a))
      by_cases h_77 : (∃ i,(z i).2.val=12 ∧ (z i).1≠(z 0).1)
      ·
        have b77 : plus l z d 77 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 77 = true ↔ (∃ i,(z i).2.val=12 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 12 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_77)
        by_cases h_13 : (∃ i,(z i).2.val=12 ∧ (z i).1=(z 0).1)
        ·
          have b13 : plus l z d 13 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 13 = true ↔ (∃ i,(z i).2.val=12 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 12 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_13)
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
              exact peel_all [41,169] _ (Reuse27.last_12 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b20,b84]) rfl
            ·
              have b20 : plus l z d 20 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 19 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_20) (eq.mp a))
              by_cases h_116 : (∃ i,(z i).2.val=51 ∧ (z i).1≠(z 0).1)
              ·
                have b116 : plus l z d 116 = true := by
                  rw [plus,if_pos (by decide)]
                  have eq : total l z d 116 = true ↔ (∃ i,(z i).2.val=51 ∧ (z i).1≠(z 0).1) := by
                    rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                    change assign z (slot 51 1) = true ↔ _
                    rw [cell (p:=z) (by decide) (by decide)]
                    simp [Seen,col,layer,pack]
                  exact eq.mpr (h_116)
                by_cases h_52 : (∃ i,(z i).2.val=51 ∧ (z i).1=(z 0).1)
                ·
                  have b52 : plus l z d 52 = true := by
                    rw [plus,if_pos (by decide)]
                    have eq : total l z d 52 = true ↔ (∃ i,(z i).2.val=51 ∧ (z i).1=(z 0).1) := by
                      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                      change assign z (slot 51 0) = true ↔ _
                      rw [cell (p:=z) (by decide) (by decide)]
                      simp [Seen,col,layer,pack]
                    exact eq.mpr (h_52)
                  exact peel_all [105,233] _ (Reuse27.last_11 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b52,b116]) rfl
                ·
                  have b52 : plus l z d 52 = false := by
                    rw [plus,if_pos (by decide)]
                    have eq : total l z d 52 = true ↔ (∃ i,(z i).2.val=51 ∧ (z i).1=(z 0).1) := by
                      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                      change assign z (slot 51 0) = true ↔ _
                      rw [cell (p:=z) (by decide) (by decide)]
                      simp [Seen,col,layer,pack]
                    exact Bool.eq_false_iff.mpr (fun a => (h_52) (eq.mp a))
                  exact peel_all [5,6,9,24,27,31,40,56,58,64,103,104,114,128,134,153,155,156,169,205,224,233,242,256] _ (Reuse27.last_10 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b13,b15,b20,b28,b29,b32,b51,b52,b57,b64,b67,b76,b77,b78,b84,b102,b112,b116,b121,b128]) rfl
              ·
                have b116 : plus l z d 116 = false := by
                  rw [plus,if_pos (by decide)]
                  have eq : total l z d 116 = true ↔ (∃ i,(z i).2.val=51 ∧ (z i).1≠(z 0).1) := by
                    rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                    change assign z (slot 51 1) = true ↔ _
                    rw [cell (p:=z) (by decide) (by decide)]
                    simp [Seen,col,layer,pack]
                  exact Bool.eq_false_iff.mpr (fun a => (h_116) (eq.mp a))
                by_cases h_52 : (∃ i,(z i).2.val=51 ∧ (z i).1=(z 0).1)
                ·
                  have b52 : plus l z d 52 = true := by
                    rw [plus,if_pos (by decide)]
                    have eq : total l z d 52 = true ↔ (∃ i,(z i).2.val=51 ∧ (z i).1=(z 0).1) := by
                      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                      change assign z (slot 51 0) = true ↔ _
                      rw [cell (p:=z) (by decide) (by decide)]
                      simp [Seen,col,layer,pack]
                    exact eq.mpr (h_52)
                  exact peel_all [5,6,9,24,27,31,40,56,58,64,103,105,114,128,134,153,155,156,169,205,224,232,242,256] _ (Reuse27.last_9 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b13,b15,b20,b28,b29,b32,b51,b52,b57,b64,b67,b76,b77,b78,b84,b102,b112,b116,b121,b128]) rfl
                ·
                  have b52 : plus l z d 52 = false := by
                    rw [plus,if_pos (by decide)]
                    have eq : total l z d 52 = true ↔ (∃ i,(z i).2.val=51 ∧ (z i).1=(z 0).1) := by
                      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                      change assign z (slot 51 0) = true ↔ _
                      rw [cell (p:=z) (by decide) (by decide)]
                      simp [Seen,col,layer,pack]
                    exact Bool.eq_false_iff.mpr (fun a => (h_52) (eq.mp a))
                  exact peel_all [5,6,9,24,27,31,40,56,58,64,103,104,114,128,134,153,155,156,169,205,224,232,242,256] _ (Reuse27.last_8 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b13,b15,b20,b28,b29,b32,b51,b52,b57,b64,b67,b76,b77,b78,b84,b102,b112,b116,b121,b128]) rfl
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
                  exact peel_all [5,9,17,41] _ (Reuse27.last_7 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl <;> simp [b2,b4,b8,b20]) rfl
                ·
                  have b8 : plus l z d 8 = false := by
                    rw [plus,if_pos (by decide)]
                    have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
                      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                      change assign z (slot 7 0) = true ↔ _
                      rw [cell (p:=z) (by decide) (by decide)]
                      simp [Seen,col,layer,pack]
                    exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
                  exact peel_all [5,6,9,16,24,27,31,41,56,58,64,103,114,128,134,145,153,155,156,168,205,242,256] _ (Reuse27.last_6 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b13,b15,b20,b28,b29,b32,b51,b57,b64,b67,b72,b76,b77,b78,b84,b102,b121,b128]) rfl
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
                  exact peel_all [5,9,17,41] _ (Reuse27.last_5 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl <;> simp [b2,b4,b8,b20]) rfl
                ·
                  have b8 : plus l z d 8 = false := by
                    rw [plus,if_pos (by decide)]
                    have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
                      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                      change assign z (slot 7 0) = true ↔ _
                      rw [cell (p:=z) (by decide) (by decide)]
                      simp [Seen,col,layer,pack]
                    exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
                  exact peel_all [5,6,9,16,24,27,31,41,56,58,64,103,114,128,134,144,153,155,156,168,205,224,242,256] _ (Reuse27.last_4 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b13,b15,b20,b28,b29,b32,b51,b57,b64,b67,b72,b76,b77,b78,b84,b102,b112,b121,b128]) rfl
            ·
              have b20 : plus l z d 20 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 19 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_20) (eq.mp a))
              exact peel_all [5,6,9,24,27,31,40,56,58,64,103,114,128,134,153,155,156,168,205,224,242,256] _ (Reuse27.last_3 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b13,b15,b20,b28,b29,b32,b51,b57,b64,b67,b76,b77,b78,b84,b102,b112,b121,b128]) rfl
        ·
          have b13 : plus l z d 13 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 13 = true ↔ (∃ i,(z i).2.val=12 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 12 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_13) (eq.mp a))
          exact peel_all [26] _ (Reuse27.last_2 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl <;> simp [b13]) rfl
      ·
        have b77 : plus l z d 77 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 77 = true ↔ (∃ i,(z i).2.val=12 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 12 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_77) (eq.mp a))
        by_cases h_13 : (∃ i,(z i).2.val=12 ∧ (z i).1=(z 0).1)
        ·
          have b13 : plus l z d 13 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 13 = true ↔ (∃ i,(z i).2.val=12 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 12 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_13)
          exact peel_all [154] _ (Reuse27.last_1 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl <;> simp [b77]) rfl
        ·
          have b13 : plus l z d 13 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 13 = true ↔ (∃ i,(z i).2.val=12 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 12 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_13) (eq.mp a))
          exact peel_all [26] _ (Reuse27.last_0 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl <;> simp [b13]) rfl
