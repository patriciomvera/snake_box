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
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 138005018599635)) (leaf 51944013910)) (.fork (leaf 5014111) (leaf 68725987057749))) (.fork (.fork (.fork (leaf 4424137) (leaf 1064700371882249584611865968782)) (leaf 473980461859)) (.fork (leaf 57269049) (leaf 114912723574861)))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 841863304062557166928214392852)) (leaf 455858856691)) (.fork (leaf 55794309) (leaf 96218744217647))) (.fork (.fork (.fork (leaf 4473301) (leaf 1183547452611514839356069363806)) (leaf 53332287348821)) (.fork (leaf 38655893521) (leaf 132506789388489))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(monoC true 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 16 32 8 (by decide +kernel))⟩,⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 140204444672215)) (leaf 443643552467)) (.fork (leaf 54696447) (leaf 72020360470531))) (.fork (.fork (.fork (leaf 4456849) (leaf 1138976170883411369896697168012)) (leaf 34636696870927)) (.fork (leaf 58219437) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 935920755438411884356153589818)) (leaf 466060649233)) (.fork (leaf 56515293) (leaf 103915996995637))) (.fork (.fork (leaf 4522395) (leaf 62129454243913)) (.fork (leaf 45099130993) (leaf 137997233135739))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(incC true 8 16 5 (by decide +kernel))⟩,⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,(incC true 23 47 7 (by decide +kernel))⟩,⟨(monoC true 21 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 139105067032699)) (leaf 54494462076)) (.fork (leaf 53942691) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 4432411) (leaf 1129066605497276867736515969096)) (leaf 478410187567)) (.fork (leaf 57826173) (leaf 119307817394325)))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 911196409186092210183895384112)) (leaf 461765157637)) (.fork (leaf 56154801) (leaf 99517413531813))) (.fork (.fork (.fork (leaf 4489677) (leaf 1247920940039696207939779362936)) (leaf 62125695672337)) (.fork (leaf 43085619283) (leaf 134705812644067))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩,(incC true 31 62 11 (by decide +kernel))⟩,⟨(monoC true 28 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(monoC true 19 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 655) (leaf 140204713140347)) (leaf 452637237995)) (.fork (leaf 55220799) (leaf 87421576536091))) (.fork (.fork (.fork (leaf 4456919) (leaf 1158785629363639204299945443412)) (leaf 52228882915343)) (.fork (leaf 58384737) (leaf 132503030833297)))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 1015176725534081272640691126410)) (leaf 470758843163)) (.fork (leaf 56908557) (leaf 106115691372719))) (.fork (.fork (leaf 4555177) (leaf 66526963769429)) (.fork (leaf 49259331630) (leaf 138003676356763))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,(incC true 14 28 6 (by decide +kernel))⟩,⟨(monoC true 14 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel))⟩,⟨(endC h 47 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 22 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 139104127393965)) (leaf 53286355050)) (.fork (leaf 53002939) (leaf 68727597867061))) (.fork (.fork (.fork (leaf 4424165) (leaf 1104319288879598739917588643902)) (leaf 476665144109)) (.fork (leaf 57613155) (leaf 117110136316053)))) (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 871577492225609516479488327712)) (leaf 460154348287)) (.fork (leaf 55974555) (leaf 97318390276241))) (.fork (.fork (.fork (leaf 4489617) (leaf 1223161534459014884902752075886)) (leaf 53332690001951)) (.fork (leaf 42548682827) (leaf 133606435217507))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩,(incC true 30 61 9 (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(incC true 19 38 7 (by decide +kernel))⟩,⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 140204578693311)) (leaf 448207512287)) (.fork (leaf 54893079) (leaf 83022725570691))) (.fork (.fork (.fork (leaf 4456895) (leaf 1153833264669796396540917596242)) (leaf 43432789811215)) (.fork (leaf 58384693) (leaf 128108474212521)))) (.fork (.fork (.fork (.fork (leaf 4407759) (leaf 990414902064831194602836918288)) (leaf 467671458581)) (.fork (leaf 56711925) (leaf 106114751766697))) (.fork (.fork (leaf 4538779) (leaf 62129856913511)) (.fork (leaf 47380054034) (leaf 138001528610971))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩,(incC true 11 22 6 (by decide +kernel))⟩,⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(incC true 24 49 8 (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [51, 52, 55, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 577) (leaf 140202699579599)) (leaf 437468783299)) (.fork (leaf 54499815) (leaf 69826975162455))) (.fork (.fork (.fork (leaf 4440525) (leaf 1134023806189564056888371396682)) (leaf 25840603766799)) (.fork (leaf 58022805) (leaf 122609976598727)))) (.fork (.fork (.fork (.fork (leaf 4342033) (leaf 931005867666333555936184696888)) (leaf 464449839883)) (.fork (leaf 56335047) (leaf 101716973658265))) (.fork (.fork (.fork (leaf 4506027) (leaf 1257824460501553204927940493436)) (leaf 62128917192721)) (.fork (leaf 43756789853) (leaf 136904835899561))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩,(incC true 4 8 3 (by decide +kernel))⟩,⟨(monoC true 10 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 103, 107, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 22 44 6 (by decide +kernel))⟩,⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 817101480593356630685620125706)) (leaf 454248047345)) (.fork (leaf 55417431) (leaf 95115071070253))) (.fork (.fork (.fork (leaf 4473267) (leaf 1163737994057486516208356474966)) (leaf 53331750395921)) (.fork (leaf 58384767) (leaf 132505178579089)))) (.fork (.fork (.fork (.fork (leaf 4424105) (leaf 1054795642494563965795006758954)) (leaf 472369652513)) (.fork (leaf 57088803) (leaf 112711552868493))) (.fork (.fork (leaf 4563499) (leaf 66528440279095)) (.fork (leaf 50601672770) (leaf 138004616012003))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(monoC true 15 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,⟨(endC h 62 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 139100905971885)) (leaf 52615184480)) (.fork (leaf 5021876) (leaf 68727060930605))) (.fork (.fork (.fork (leaf 4424149) (leaf 1079557465668652625655670014100)) (leaf 475322802985)) (.fork (leaf 57449295) (leaf 114912858316945)))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 871577492225609515379708264480)) (leaf 457201197817)) (.fork (leaf 55827081) (leaf 97318390046765))) (.fork (.fork (.fork (leaf 4473317) (leaf 1198399711211152762293703704676)) (leaf 53332555800661)) (.fork (leaf 40266702889) (leaf 132507191861423))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,(carry (missingC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 25 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(incC true 17 35 7 (by decide +kernel))⟩,⟨(monoC true 17 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 140204578398331)) (leaf 445254361817)) (.fork (leaf 54860307) (leaf 76425118900227))) (.fork (.fork (.fork (leaf 4456865) (leaf 1143928535577249675704961974350)) (leaf 40133315338245)) (.fork (leaf 58384657) (leaf 125908377247941)))) (.fork (.fork (.fork (.fork (leaf 4407731) (leaf 945862961526514563876414799934)) (leaf 466329117457)) (.fork (leaf 56548065) (leaf 106113677861009))) (.fork (.fork (leaf 4522453) (leaf 62129856897071)) (.fork (leaf 46843117578) (leaf 138001260109979))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(endC h 7 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(incC true 23 47 9 (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 139105067229307)) (leaf 435857973953)) (.fork (leaf 54319569) (leaf 69826572574823))) (.fork (.fork (.fork (leaf 4440493) (leaf 1129071441495703231432567619656)) (leaf 11545476112387)) (.fork (leaf 57990033) (leaf 119311441666201)))) (.fork (.fork (.fork (.fork (leaf 4325753) (leaf 911196409186092210184164016176)) (leaf 463107498759)) (.fork (leaf 56187573) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 4497955) (leaf 1247920940039705221737177612408)) (leaf 62127843418129)) (.fork (leaf 43354087511) (leaf 136903762026649))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 21 42 7 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 42 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 732911281978543932467369525284)) (leaf 453979579121)) (.fork (leaf 55253571) (leaf 91818818592899))) (.fork (.fork (.fork (leaf 4465183) (leaf 1163730740281207899548793618518)) (leaf 52232641437727)) (.fork (leaf 58384761) (leaf 132503030849709)))) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 1049828770395719859609753681960)) (leaf 472101184289)) (.fork (leaf 57056031) (leaf 109411004637315))) (.fork (.fork (leaf 4555189) (leaf 66528037642343)) (.fork (leaf 50064736314) (leaf 138004481663099))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel))⟩,(incC true 15 31 5 (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(incC true 27 55 8 (by decide +kernel))⟩,⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 139105066262651)) (leaf 53823291506)) (.fork (leaf 53565813) (leaf 69825364353055))) (.fork (.fork (.fork (leaf 4424185) (leaf 1109271653573455062323789299776)) (leaf 476933612333)) (.fork (leaf 57645927) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 4292961) (leaf 871577492225609516479488393296)) (leaf 461496689413)) (.fork (leaf 56007327) (leaf 97318524526761))) (.fork (.fork (.fork (leaf 4489645) (leaf 1228113899115955198962762645616)) (leaf 56630151028807)) (.fork (leaf 42817151055) (leaf 134702859460661))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(incC true 30 61 11 (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,(incC true 20 41 6 (by decide +kernel))⟩,⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 140204578824415)) (leaf 451160662759)) (.fork (leaf 55056939) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 4456905) (leaf 1158778375661147563935220793428)) (leaf 44535523155985)) (.fork (leaf 58384719) (leaf 130304007577645)))) (.fork (.fork (.fork (.fork (leaf 4407767) (leaf 1010224359954776731096469012504)) (leaf 470490374939)) (.fork (leaf 56875785) (leaf 106115288703129))) (.fork (.fork (leaf 4538829) (leaf 65428391780451)) (.fork (leaf 48453926946) (leaf 138003407855771))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(incC true 13 26 6 (by decide +kernel))⟩,⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel))⟩,⟨(endC h 38 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(incC true 26 52 7 (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 601) (leaf 140203907735727)) (leaf 440556167885)) (.fork (leaf 54532587) (leaf 72018749857795))) (.fork (.fork (.fork (leaf 4440547) (leaf 1138976170883411369896294056012)) (leaf 26941189365801)) (.fork (leaf 58186665) (leaf 124801751244899)))) (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 931005867666333557036501631032)) (leaf 464718308107)) (.fork (leaf 56367819) (leaf 103915996749877))) (.fork (.fork (leaf 4506085) (leaf 62128917192781)) (.fork (leaf 44562194537) (leaf 136905372803301))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩,(incC true 6 13 4 (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 827006209981051255601953816590)) (leaf 455590388467)) (.fork (leaf 55450203) (leaf 96216999387271))) (.fork (.fork (.fork (leaf 4473289) (leaf 1178595087991454503742496538716)) (leaf 53331750412305)) (.fork (leaf 38118957065) (leaf 132505178595533)))) (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 1064685864255900868649226977326)) (leaf 473711993635)) (.fork (leaf 57236277) (leaf 113811198697607))) (.fork (.fork (leaf 4972718) (leaf 68723570810925)) (.fork (leaf 51407077454) (leaf 138005018271867))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel))⟩,(incC true 28 56 9 (by decide +kernel))⟩,⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 138005287166179)) (leaf 52212482138)) (.fork (leaf 5021748) (leaf 68726792233005))) (.fork (.fork (.fork (leaf 4424141) (leaf 1074605100974805312646807699506)) (leaf 475188568873)) (.fork (leaf 57285435) (leaf 114912724066449)))) (.fork (.fork (.fork (.fork (leaf 4227417) (leaf 851768033450220264447797690392)) (leaf 457066963705)) (.fork (leaf 55810695) (leaf 97318389293101))) (.fork (.fork (.fork (leaf 4473315) (leaf 1193447346517305449837751713954)) (leaf 53332555767885)) (.fork (leaf 39729766433) (leaf 132507057627309))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 44 (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 25 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩,(incC true 29 59 9 (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(monoC true 17 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 140204577906811)) (leaf 445120127705)) (.fork (leaf 54712833) (leaf 72022507954179))) (.fork (.fork (.fork (leaf 4456857) (leaf 1143928535060736335292688089166)) (leaf 37933755179011)) (.fork (leaf 58383297) (leaf 125907840344261)))) (.fork (.fork (.fork (.fork (leaf 4407727) (leaf 940910596906454227163330347068)) (leaf 466194883345)) (.fork (leaf 56531679) (leaf 103916265447477))) (.fork (.fork (leaf 4522433) (leaf 62129722466349)) (.fork (leaf 45501833335) (leaf 138001260044443))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 9 19 5 (by decide +kernel))⟩,⟨(monoC true 11 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,(incC true 23 47 8 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 139105067163771)) (leaf 54628696190)) (.fork (leaf 53959077) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 4440475) (leaf 1129071441200555326253214793800)) (leaf 7147429601283)) (.fork (leaf 57842559) (leaf 119309428072601)))) (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 911196409186092210184163819568)) (leaf 462973264647)) (.fork (leaf 56171187) (leaf 99517815234611))) (.fork (.fork (.fork (leaf 4489713) (leaf 1247920940039705221736103870584)) (leaf 62125695688749)) (.fork (leaf 43219853397) (leaf 136901614280857))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [80, 92, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 21 42 6 (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 673482905652448238364382052364)) (leaf 452771472107)) (.fork (leaf 55237185) (leaf 89619258433539))) (.fork (.fork (.fork (leaf 4456927) (leaf 1158785629363652716748094996564)) (leaf 52229017165851)) (.fork (leaf 58384753) (leaf 132503030833321)))) (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 1030033819615609698666218127392)) (leaf 470893077275)) (.fork (leaf 56924943) (leaf 107211444477955))) (.fork (.fork (leaf 4555181) (leaf 66526963769431)) (.fork (leaf 49796268086) (leaf 138004481400955))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩,⟨(monoC true 14 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(endC h 55 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(incC true 26 52 10 (by decide +kernel))⟩,⟨(monoC true 23 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 139104664461493)) (leaf 53689057392)) (.fork (leaf 53188935) (leaf 69823216607263))) (.fork (.fork (.fork (leaf 4424177) (leaf 1109271653573446052925511303232)) (leaf 476799378221)) (.fork (leaf 57629541) (leaf 118207768879239)))) (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 871577492225609516479488393248)) (leaf 460288582399)) (.fork (leaf 55990941) (leaf 97318524526737))) (.fork (.fork (.fork (leaf 4489627) (leaf 1228113899115946189564484649072)) (leaf 56628003282983)) (.fork (leaf 42686259806) (leaf 134702322065461))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩,⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 647) (leaf 140204578791547)) (leaf 451026428647)) (.fork (leaf 55040553) (leaf 84122371432583))) (.fork (.fork (.fork (leaf 4456897) (leaf 1153833264669805403740172337234)) (leaf 43433863667727)) (.fork (leaf 58384717) (leaf 129207986053219)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 990414902064898750246514917392)) (leaf 467805692693)) (.fork (leaf 56728311) (leaf 106114751783085))) (.fork (.fork (leaf 4538825) (leaf 65427989127267)) (.fork (leaf 48051224604) (leaf 138003407790235))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 13 26 5 (by decide +kernel))⟩,⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 140203773255855)) (leaf 440421933773)) (.fork (leaf 54516201) (leaf 69827109511271))) (.fork (.fork (.fork (leaf 4440533) (leaf 1138976170883397857448144502860)) (leaf 26941189365777)) (.fork (leaf 58039191) (leaf 124801482793059)))) (.fork (.fork (.fork (.fork (leaf 4358513) (leaf 931005867666333557035696324664)) (leaf 464584073995)) (.fork (leaf 56351433) (leaf 103915460059181))) (.fork (.fork (leaf 4506059) (leaf 62128917192777)) (.fork (leaf 43891023967) (leaf 136904835899593))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(incC true 6 13 3 (by decide +kernel))⟩,⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 22 44 7 (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 46 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 822024830477183337389646970892)) (leaf 455456154355)) (.fork (leaf 55433817) (leaf 95119231787051))) (.fork (.fork (.fork (leaf 4473269) (leaf 1163737994057491022557568221270)) (leaf 53331750395977)) (.fork (leaf 58399683) (leaf 132505178579145)))) (.fork (.fork (.fork (.fork (leaf 4424109) (leaf 1059748007188411278803332268172)) (leaf 473577759523)) (.fork (leaf 57105189) (leaf 112713566101581))) (.fork (.fork (leaf 4972590) (leaf 66528440279127)) (.fork (leaf 51004375112) (leaf 138004750229731))))) :=
  ⟨⟨⟨⟨⟨(limitC h true),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨(monoC true 15 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,(incC true 28 56 8 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 139103053717709)) (leaf 52883652708)) (.fork (leaf 5218380) (leaf 68727329169461))) (.fork (.fork (.fork (leaf 4424157) (leaf 1084509830141125496230477217846)) (leaf 475457037097)) (.fork (leaf 57465681) (leaf 114912858317001)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 871577492225609516479219892256)) (leaf 457335431929)) (.fork (leaf 55958169) (leaf 97318390243373))) (.fork (.fork (.fork (leaf 4473337) (leaf 1223161534459014884902751813742)) (leaf 53332689936415)) (.fork (leaf 41743278143) (leaf 133606032564323))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(incC true 29 59 11 (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(incC true 17 35 8 (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 643) (leaf 140204578660475)) (leaf 448073278175)) (.fork (leaf 54876693) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4456873) (leaf 1143928535577249675705230868558)) (leaf 40134925950981)) (.fork (leaf 58384681) (leaf 127008827564131)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 990405230067978467210733617168)) (leaf 467537224469)) (.fork (leaf 56695539) (leaf 106114751766673))) (.fork (.fork (leaf 4530727) (leaf 62129856897103)) (.fork (leaf 47245819920) (leaf 138001394393243))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(endC h 19 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(incC true 24 49 7 (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 140200686117039)) (leaf 437334549187)) (.fork (leaf 54335955) (leaf 69826975162423))) (.fork (.fork (.fork (leaf 4440501) (leaf 1129071441495734758279360872520)) (leaf 22541129293829)) (.fork (leaf 58006419) (leaf 120409073868827)))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 911196409186092210184164016208)) (leaf 463241732871)) (.fork (leaf 56318661) (leaf 100616656707719))) (.fork (.fork (.fork (leaf 4506001) (leaf 1252872095844639916863203786938)) (leaf 62127843434513)) (.fork (leaf 43488321625) (leaf 136903762043033))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,(incC true 4 8 2 (by decide +kernel))⟩,⟨(monoC true 9 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 762606125262424593148619816980)) (leaf 454113813233)) (.fork (leaf 55401045) (leaf 91819355463811))) (.fork (.fork (.fork (leaf 4473257) (leaf 1163737993836125587323841855574)) (leaf 53328528793617)) (.fork (leaf 58384765) (leaf 132504104607917)))) (.fork (.fork (.fork (.fork (leaf 4424089) (leaf 1049843277800734667185862017064)) (leaf 472235418401)) (.fork (leaf 57072417) (leaf 109412615250051))) (.fork (.fork (leaf 4555259) (leaf 66528305913909)) (.fork (leaf 50467438656) (leaf 138004481728715))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(incC true 15 31 6 (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,⟨(endC h 61 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(incC true 27 55 9 (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 139105066770555)) (leaf 54225993848)) (.fork (leaf 53582199) (leaf 69825364418591))) (.fork (.fork (.fork (leaf 4424189) (leaf 1109271653573455062324326301760)) (leaf 478275953455)) (.fork (leaf 57662313) (leaf 118211393151111)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 911196409186092209084383756336)) (leaf 461630923525)) (.fork (leaf 56138415) (leaf 99516876496949))) (.fork (.fork (.fork (leaf 4489665) (leaf 1228113899115955198964373520496)) (leaf 61029808201775)) (.fork (leaf 42951385169) (leaf 134705544077493))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 59 (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,(incC true 31 62 10 (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 20 41 7 (by decide +kernel))⟩,⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 140204578857083)) (leaf 452503003883)) (.fork (leaf 55073325) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 4456911) (leaf 1158785629216065251710269030484)) (leaf 48934106603603)) (.fork (leaf 58384725) (leaf 130307497500845)))) (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 1010224360840220446634527490072)) (leaf 470624609051)) (.fork (leaf 56892171) (leaf 106115557138605))) (.fork (.fork (leaf 4538837) (leaf 66526963769417)) (.fork (leaf 48856629288) (leaf 138003542139035))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 14 28 5 (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(incC true 26 52 8 (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 140203907735759)) (leaf 443509318355)) (.fork (leaf 54680061) (leaf 72019286728707))) (.fork (.fork (.fork (leaf 4440549) (leaf 1138976170883411369896697167948)) (leaf 29140078338053)) (.fork (leaf 58203051) (leaf 124802288115811)))) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 931005867666333557036501762104)) (leaf 464852542219)) (.fork (leaf 56498907) (leaf 103915996946493))) (.fork (.fork (leaf 4506097) (leaf 62129454243881)) (.fork (leaf 44964896879) (leaf 136905641205941))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(monoC true 11 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 22 44 9 (by decide +kernel))⟩,⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 30] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 841863304062557165278745624596)) (leaf 455724622579)) (.fork (leaf 55777923) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 4473299) (leaf 1183547452611514839355532492894)) (leaf 53332287332425)) (.fork (leaf 38521659407) (leaf 132506789388457)))) (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 1064700371365736244199323451438)) (leaf 473846227747)) (.fork (leaf 57252663) (leaf 113812943986823))) (.fork (.fork (leaf 5014110) (leaf 68725987057741)) (.fork (leaf 51809779796) (leaf 138005018534011))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 16 32 7 (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 138005018599635)) (leaf 51944013910)) (.fork (leaf 5014111) (leaf 68725987057749))) (.fork (.fork (.fork (leaf 4424137) (leaf 1064700371882249584611865968782)) (leaf 473980461859)) (.fork (leaf 57269049) (leaf 114912723574861)))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 841863304062557166928214392852)) (leaf 455858856691)) (.fork (leaf 55794309) (leaf 96218744217647))) (.fork (.fork (.fork (leaf 4473301) (leaf 1183547452611514839356069363806)) (leaf 53332287348821)) (.fork (leaf 38655893521) (leaf 132506789388489))))) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 140204444672215)) (leaf 443643552467)) (.fork (leaf 54696447) (leaf 72020360470531))) (.fork (.fork (.fork (leaf 4456849) (leaf 1138976170883411369896697168012)) (leaf 34636696870927)) (.fork (leaf 58219437) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 935920755438411884356153589818)) (leaf 466060649233)) (.fork (leaf 56515293) (leaf 103915996995637))) (.fork (.fork (leaf 4522395) (leaf 62129454243913)) (.fork (leaf 45099130993) (leaf 137997233135739)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 139105067032699)) (leaf 54494462076)) (.fork (leaf 53942691) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 4432411) (leaf 1129066605497276867736515969096)) (leaf 478410187567)) (.fork (leaf 57826173) (leaf 119307817394325)))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 911196409186092210183895384112)) (leaf 461765157637)) (.fork (leaf 56154801) (leaf 99517413531813))) (.fork (.fork (.fork (leaf 4489677) (leaf 1247920940039696207939779362936)) (leaf 62125695672337)) (.fork (leaf 43085619283) (leaf 134705812644067))))) (.fork (.fork (.fork (.fork (.fork (leaf 655) (leaf 140204713140347)) (leaf 452637237995)) (.fork (leaf 55220799) (leaf 87421576536091))) (.fork (.fork (.fork (leaf 4456919) (leaf 1158785629363639204299945443412)) (leaf 52228882915343)) (.fork (leaf 58384737) (leaf 132503030833297)))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 1015176725534081272640691126410)) (leaf 470758843163)) (.fork (leaf 56908557) (leaf 106115691372719))) (.fork (.fork (leaf 4555177) (leaf 66526963769429)) (.fork (leaf 49259331630) (leaf 138003676356763))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 139104127393965)) (leaf 53286355050)) (.fork (leaf 53002939) (leaf 68727597867061))) (.fork (.fork (.fork (leaf 4424165) (leaf 1104319288879598739917588643902)) (leaf 476665144109)) (.fork (leaf 57613155) (leaf 117110136316053)))) (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 871577492225609516479488327712)) (leaf 460154348287)) (.fork (leaf 55974555) (leaf 97318390276241))) (.fork (.fork (.fork (leaf 4489617) (leaf 1223161534459014884902752075886)) (leaf 53332690001951)) (.fork (leaf 42548682827) (leaf 133606435217507))))) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 140204578693311)) (leaf 448207512287)) (.fork (leaf 54893079) (leaf 83022725570691))) (.fork (.fork (.fork (leaf 4456895) (leaf 1153833264669796396540917596242)) (leaf 43432789811215)) (.fork (leaf 58384693) (leaf 128108474212521)))) (.fork (.fork (.fork (.fork (leaf 4407759) (leaf 990414902064831194602836918288)) (leaf 467671458581)) (.fork (leaf 56711925) (leaf 106114751766697))) (.fork (.fork (leaf 4538779) (leaf 62129856913511)) (.fork (leaf 47380054034) (leaf 138001528610971)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 577) (leaf 140202699579599)) (leaf 437468783299)) (.fork (leaf 54499815) (leaf 69826975162455))) (.fork (.fork (.fork (leaf 4440525) (leaf 1134023806189564056888371396682)) (leaf 25840603766799)) (.fork (leaf 58022805) (leaf 122609976598727)))) (.fork (.fork (.fork (.fork (leaf 4342033) (leaf 931005867666333555936184696888)) (leaf 464449839883)) (.fork (leaf 56335047) (leaf 101716973658265))) (.fork (.fork (.fork (leaf 4506027) (leaf 1257824460501553204927940493436)) (leaf 62128917192721)) (.fork (leaf 43756789853) (leaf 136904835899561))))) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 817101480593356630685620125706)) (leaf 454248047345)) (.fork (leaf 55417431) (leaf 95115071070253))) (.fork (.fork (.fork (leaf 4473267) (leaf 1163737994057486516208356474966)) (leaf 53331750395921)) (.fork (leaf 58384767) (leaf 132505178579089)))) (.fork (.fork (.fork (.fork (leaf 4424105) (leaf 1054795642494563965795006758954)) (leaf 472369652513)) (.fork (leaf 57088803) (leaf 112711552868493))) (.fork (.fork (leaf 4563499) (leaf 66528440279095)) (.fork (leaf 50601672770) (leaf 138004616012003)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 139100905971885)) (leaf 52615184480)) (.fork (leaf 5021876) (leaf 68727060930605))) (.fork (.fork (.fork (leaf 4424149) (leaf 1079557465668652625655670014100)) (leaf 475322802985)) (.fork (leaf 57449295) (leaf 114912858316945)))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 871577492225609515379708264480)) (leaf 457201197817)) (.fork (leaf 55827081) (leaf 97318390046765))) (.fork (.fork (.fork (leaf 4473317) (leaf 1198399711211152762293703704676)) (leaf 53332555800661)) (.fork (leaf 40266702889) (leaf 132507191861423))))) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 140204578398331)) (leaf 445254361817)) (.fork (leaf 54860307) (leaf 76425118900227))) (.fork (.fork (.fork (leaf 4456865) (leaf 1143928535577249675704961974350)) (leaf 40133315338245)) (.fork (leaf 58384657) (leaf 125908377247941)))) (.fork (.fork (.fork (.fork (leaf 4407731) (leaf 945862961526514563876414799934)) (leaf 466329117457)) (.fork (leaf 56548065) (leaf 106113677861009))) (.fork (.fork (leaf 4522453) (leaf 62129856897071)) (.fork (leaf 46843117578) (leaf 138001260109979)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 139105067229307)) (leaf 435857973953)) (.fork (leaf 54319569) (leaf 69826572574823))) (.fork (.fork (.fork (leaf 4440493) (leaf 1129071441495703231432567619656)) (leaf 11545476112387)) (.fork (leaf 57990033) (leaf 119311441666201)))) (.fork (.fork (.fork (.fork (leaf 4325753) (leaf 911196409186092210184164016176)) (leaf 463107498759)) (.fork (leaf 56187573) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 4497955) (leaf 1247920940039705221737177612408)) (leaf 62127843418129)) (.fork (leaf 43354087511) (leaf 136903762026649))))) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 732911281978543932467369525284)) (leaf 453979579121)) (.fork (leaf 55253571) (leaf 91818818592899))) (.fork (.fork (.fork (leaf 4465183) (leaf 1163730740281207899548793618518)) (leaf 52232641437727)) (.fork (leaf 58384761) (leaf 132503030849709)))) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 1049828770395719859609753681960)) (leaf 472101184289)) (.fork (leaf 57056031) (leaf 109411004637315))) (.fork (.fork (leaf 4555189) (leaf 66528037642343)) (.fork (leaf 50064736314) (leaf 138004481663099))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 139105066262651)) (leaf 53823291506)) (.fork (leaf 53565813) (leaf 69825364353055))) (.fork (.fork (.fork (leaf 4424185) (leaf 1109271653573455062323789299776)) (leaf 476933612333)) (.fork (leaf 57645927) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 4292961) (leaf 871577492225609516479488393296)) (leaf 461496689413)) (.fork (leaf 56007327) (leaf 97318524526761))) (.fork (.fork (.fork (leaf 4489645) (leaf 1228113899115955198962762645616)) (leaf 56630151028807)) (.fork (leaf 42817151055) (leaf 134702859460661))))) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 140204578824415)) (leaf 451160662759)) (.fork (leaf 55056939) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 4456905) (leaf 1158778375661147563935220793428)) (leaf 44535523155985)) (.fork (leaf 58384719) (leaf 130304007577645)))) (.fork (.fork (.fork (.fork (leaf 4407767) (leaf 1010224359954776731096469012504)) (leaf 470490374939)) (.fork (leaf 56875785) (leaf 106115288703129))) (.fork (.fork (leaf 4538829) (leaf 65428391780451)) (.fork (leaf 48453926946) (leaf 138003407855771)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 601) (leaf 140203907735727)) (leaf 440556167885)) (.fork (leaf 54532587) (leaf 72018749857795))) (.fork (.fork (.fork (leaf 4440547) (leaf 1138976170883411369896294056012)) (leaf 26941189365801)) (.fork (leaf 58186665) (leaf 124801751244899)))) (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 931005867666333557036501631032)) (leaf 464718308107)) (.fork (leaf 56367819) (leaf 103915996749877))) (.fork (.fork (leaf 4506085) (leaf 62128917192781)) (.fork (leaf 44562194537) (leaf 136905372803301))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 827006209981051255601953816590)) (leaf 455590388467)) (.fork (leaf 55450203) (leaf 96216999387271))) (.fork (.fork (.fork (leaf 4473289) (leaf 1178595087991454503742496538716)) (leaf 53331750412305)) (.fork (leaf 38118957065) (leaf 132505178595533)))) (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 1064685864255900868649226977326)) (leaf 473711993635)) (.fork (leaf 57236277) (leaf 113811198697607))) (.fork (.fork (leaf 4972718) (leaf 68723570810925)) (.fork (leaf 51407077454) (leaf 138005018271867))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 138005287166179)) (leaf 52212482138)) (.fork (leaf 5021748) (leaf 68726792233005))) (.fork (.fork (.fork (leaf 4424141) (leaf 1074605100974805312646807699506)) (leaf 475188568873)) (.fork (leaf 57285435) (leaf 114912724066449)))) (.fork (.fork (.fork (.fork (leaf 4227417) (leaf 851768033450220264447797690392)) (leaf 457066963705)) (.fork (leaf 55810695) (leaf 97318389293101))) (.fork (.fork (.fork (leaf 4473315) (leaf 1193447346517305449837751713954)) (leaf 53332555767885)) (.fork (leaf 39729766433) (leaf 132507057627309))))) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 140204577906811)) (leaf 445120127705)) (.fork (leaf 54712833) (leaf 72022507954179))) (.fork (.fork (.fork (leaf 4456857) (leaf 1143928535060736335292688089166)) (leaf 37933755179011)) (.fork (leaf 58383297) (leaf 125907840344261)))) (.fork (.fork (.fork (.fork (leaf 4407727) (leaf 940910596906454227163330347068)) (leaf 466194883345)) (.fork (leaf 56531679) (leaf 103916265447477))) (.fork (.fork (leaf 4522433) (leaf 62129722466349)) (.fork (leaf 45501833335) (leaf 138001260044443)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 139105067163771)) (leaf 54628696190)) (.fork (leaf 53959077) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 4440475) (leaf 1129071441200555326253214793800)) (leaf 7147429601283)) (.fork (leaf 57842559) (leaf 119309428072601)))) (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 911196409186092210184163819568)) (leaf 462973264647)) (.fork (leaf 56171187) (leaf 99517815234611))) (.fork (.fork (.fork (leaf 4489713) (leaf 1247920940039705221736103870584)) (leaf 62125695688749)) (.fork (leaf 43219853397) (leaf 136901614280857))))) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 673482905652448238364382052364)) (leaf 452771472107)) (.fork (leaf 55237185) (leaf 89619258433539))) (.fork (.fork (.fork (leaf 4456927) (leaf 1158785629363652716748094996564)) (leaf 52229017165851)) (.fork (leaf 58384753) (leaf 132503030833321)))) (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 1030033819615609698666218127392)) (leaf 470893077275)) (.fork (leaf 56924943) (leaf 107211444477955))) (.fork (.fork (leaf 4555181) (leaf 66526963769431)) (.fork (leaf 49796268086) (leaf 138004481400955))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 139104664461493)) (leaf 53689057392)) (.fork (leaf 53188935) (leaf 69823216607263))) (.fork (.fork (.fork (leaf 4424177) (leaf 1109271653573446052925511303232)) (leaf 476799378221)) (.fork (leaf 57629541) (leaf 118207768879239)))) (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 871577492225609516479488393248)) (leaf 460288582399)) (.fork (leaf 55990941) (leaf 97318524526737))) (.fork (.fork (.fork (leaf 4489627) (leaf 1228113899115946189564484649072)) (leaf 56628003282983)) (.fork (leaf 42686259806) (leaf 134702322065461))))) (.fork (.fork (.fork (.fork (.fork (leaf 647) (leaf 140204578791547)) (leaf 451026428647)) (.fork (leaf 55040553) (leaf 84122371432583))) (.fork (.fork (.fork (leaf 4456897) (leaf 1153833264669805403740172337234)) (leaf 43433863667727)) (.fork (leaf 58384717) (leaf 129207986053219)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 990414902064898750246514917392)) (leaf 467805692693)) (.fork (leaf 56728311) (leaf 106114751783085))) (.fork (.fork (leaf 4538825) (leaf 65427989127267)) (.fork (leaf 48051224604) (leaf 138003407790235)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 140203773255855)) (leaf 440421933773)) (.fork (leaf 54516201) (leaf 69827109511271))) (.fork (.fork (.fork (leaf 4440533) (leaf 1138976170883397857448144502860)) (leaf 26941189365777)) (.fork (leaf 58039191) (leaf 124801482793059)))) (.fork (.fork (.fork (.fork (leaf 4358513) (leaf 931005867666333557035696324664)) (leaf 464584073995)) (.fork (leaf 56351433) (leaf 103915460059181))) (.fork (.fork (leaf 4506059) (leaf 62128917192777)) (.fork (leaf 43891023967) (leaf 136904835899593))))) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 822024830477183337389646970892)) (leaf 455456154355)) (.fork (leaf 55433817) (leaf 95119231787051))) (.fork (.fork (.fork (leaf 4473269) (leaf 1163737994057491022557568221270)) (leaf 53331750395977)) (.fork (leaf 58399683) (leaf 132505178579145)))) (.fork (.fork (.fork (.fork (leaf 4424109) (leaf 1059748007188411278803332268172)) (leaf 473577759523)) (.fork (leaf 57105189) (leaf 112713566101581))) (.fork (.fork (leaf 4972590) (leaf 66528440279127)) (.fork (leaf 51004375112) (leaf 138004750229731)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 139103053717709)) (leaf 52883652708)) (.fork (leaf 5218380) (leaf 68727329169461))) (.fork (.fork (.fork (leaf 4424157) (leaf 1084509830141125496230477217846)) (leaf 475457037097)) (.fork (leaf 57465681) (leaf 114912858317001)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 871577492225609516479219892256)) (leaf 457335431929)) (.fork (leaf 55958169) (leaf 97318390243373))) (.fork (.fork (.fork (leaf 4473337) (leaf 1223161534459014884902751813742)) (leaf 53332689936415)) (.fork (leaf 41743278143) (leaf 133606032564323))))) (.fork (.fork (.fork (.fork (.fork (leaf 643) (leaf 140204578660475)) (leaf 448073278175)) (.fork (leaf 54876693) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4456873) (leaf 1143928535577249675705230868558)) (leaf 40134925950981)) (.fork (leaf 58384681) (leaf 127008827564131)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 990405230067978467210733617168)) (leaf 467537224469)) (.fork (leaf 56695539) (leaf 106114751766673))) (.fork (.fork (leaf 4530727) (leaf 62129856897103)) (.fork (leaf 47245819920) (leaf 138001394393243)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 140200686117039)) (leaf 437334549187)) (.fork (leaf 54335955) (leaf 69826975162423))) (.fork (.fork (.fork (leaf 4440501) (leaf 1129071441495734758279360872520)) (leaf 22541129293829)) (.fork (leaf 58006419) (leaf 120409073868827)))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 911196409186092210184164016208)) (leaf 463241732871)) (.fork (leaf 56318661) (leaf 100616656707719))) (.fork (.fork (.fork (leaf 4506001) (leaf 1252872095844639916863203786938)) (leaf 62127843434513)) (.fork (leaf 43488321625) (leaf 136903762043033))))) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 762606125262424593148619816980)) (leaf 454113813233)) (.fork (leaf 55401045) (leaf 91819355463811))) (.fork (.fork (.fork (leaf 4473257) (leaf 1163737993836125587323841855574)) (leaf 53328528793617)) (.fork (leaf 58384765) (leaf 132504104607917)))) (.fork (.fork (.fork (.fork (leaf 4424089) (leaf 1049843277800734667185862017064)) (leaf 472235418401)) (.fork (leaf 57072417) (leaf 109412615250051))) (.fork (.fork (leaf 4555259) (leaf 66528305913909)) (.fork (leaf 50467438656) (leaf 138004481728715))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 139105066770555)) (leaf 54225993848)) (.fork (leaf 53582199) (leaf 69825364418591))) (.fork (.fork (.fork (leaf 4424189) (leaf 1109271653573455062324326301760)) (leaf 478275953455)) (.fork (leaf 57662313) (leaf 118211393151111)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 911196409186092209084383756336)) (leaf 461630923525)) (.fork (leaf 56138415) (leaf 99516876496949))) (.fork (.fork (.fork (leaf 4489665) (leaf 1228113899115955198964373520496)) (leaf 61029808201775)) (.fork (leaf 42951385169) (leaf 134705544077493))))) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 140204578857083)) (leaf 452503003883)) (.fork (leaf 55073325) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 4456911) (leaf 1158785629216065251710269030484)) (leaf 48934106603603)) (.fork (leaf 58384725) (leaf 130307497500845)))) (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 1010224360840220446634527490072)) (leaf 470624609051)) (.fork (leaf 56892171) (leaf 106115557138605))) (.fork (.fork (leaf 4538837) (leaf 66526963769417)) (.fork (leaf 48856629288) (leaf 138003542139035)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 140203907735759)) (leaf 443509318355)) (.fork (leaf 54680061) (leaf 72019286728707))) (.fork (.fork (.fork (leaf 4440549) (leaf 1138976170883411369896697167948)) (leaf 29140078338053)) (.fork (leaf 58203051) (leaf 124802288115811)))) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 931005867666333557036501762104)) (leaf 464852542219)) (.fork (leaf 56498907) (leaf 103915996946493))) (.fork (.fork (leaf 4506097) (leaf 62129454243881)) (.fork (leaf 44964896879) (leaf 136905641205941))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 841863304062557165278745624596)) (leaf 455724622579)) (.fork (leaf 55777923) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 4473299) (leaf 1183547452611514839355532492894)) (leaf 53332287332425)) (.fork (leaf 38521659407) (leaf 132506789388457)))) (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 1064700371365736244199323451438)) (leaf 473846227747)) (.fork (leaf 57252663) (leaf 113812943986823))) (.fork (.fork (leaf 5014110) (leaf 68725987057741)) (.fork (leaf 51809779796) (leaf 138005018534011))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h ori sub fit),(bLLLLR h ori sub fit)⟩,⟨(bLLLRL h ori sub fit),(bLLLRR h ori sub fit)⟩⟩,⟨⟨(bLLRLL h ori sub fit),(bLLRLR h ori sub fit)⟩,⟨(bLLRRL h ori sub fit),(bLLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bLRLLL h ori sub fit),(bLRLLR h ori sub fit)⟩,⟨(bLRLRL h ori sub fit),(bLRLRR h ori sub fit)⟩⟩,⟨⟨(bLRRLL h ori sub fit),(bLRRLR h ori sub fit)⟩,⟨(bLRRRL h ori sub fit),(bLRRRR h ori sub fit)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h ori sub fit),(bRLLLR h ori sub fit)⟩,⟨(bRLLRL h ori sub fit),(bRLLRR h ori sub fit)⟩⟩,⟨⟨(bRLRLL h ori sub fit),(bRLRLR h ori sub fit)⟩,⟨(bRLRRL h ori sub fit),(bRLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bRRLLL h ori sub fit),(bRRLLR h ori sub fit)⟩,⟨(bRRLRL h ori sub fit),(bRRLRR h ori sub fit)⟩⟩,⟨⟨(bRRRLL h ori sub fit),(bRRRLR h ori sub fit)⟩,⟨(bRRRRL h ori sub fit),(bRRRRR h ori sub fit)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr_0 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x43c10e81130442045c08d8121024e04b4099803b037606840cd8237047e050c0a5815302b6058c0b484e502de0834140818f09ee0f8427a820304ba05c426e818d04fe137c0cc8183051a05ec1088173081e097c0fa81650462057411c8155048205340a244f58002002c001800d063a0c7c1908323065a0c94193833306e607940f381e903d607b40fc8109042a0864087821d0226088408b811b0242049c096839709b607d40c6823109ba08e40b8824102d605140b2814d02ba055227bc0010016000c006800700220c7418f832106460cb4197839d064a0c9c199837303ca079c0f481eb03da07e408482150432043c10e81130442045c08d8121024e04b427184f903ea0eac1188209047209cc1208183028a05ec0a6817302aa05740b2816b04be05c4101817909ee060227dc00100160024009800d000a003c191829505460dcc00a802d03f200ec0de84eb0206041427d83ef07e2109c1f684f704260604148828f02f2067c0d481af036e05c4131819902d6081413f816504ae09dc0ae825102aa05340a28247048208e40fb836f09ea07fc1808307087e118c22082af060a075c15f8201041607ec1c5838d07460f041dd8493096a0204048806c89eb00040028295005213ac0818105053e074c1c483cf074a13cc1a984f5061210da27dc0010016000c006800f06460cbc1b981f9007606ec0d084eb02060414101825d04be05c40b284dd02ba06340aa827f029a06641438145033e09040d18291047206dc0fb84e706de041c27780fd039513e6000800b0012004c001800d000e0044197833107360e9c192832706660dcc01d820704d2060427b820308e20974065817101aa1374061818d098609fc215819904260a440cf44f78012004c0038011073a00ec21383f5042608241488271033e06340cc827e89c70024009803b084a138c109818d052209fc0cf819889eb00040058013000600341978331064a0c9c1998015007606f40dd81a107ca13d4101847104ba017c06581710122035426e807701720634241827f06aa0a1c23783d5041d13d6000800b0012004c00683270666005401d81bd07de109c1f6821309620a44042809b033e024405a828500ca028c107848307aa0d5423744f3805213ac08283cf03a60e241d284f1096203d407c80ee89df000400580090026000c00680070022003c18e831f06420c8c196832f06620e74192832706660dcc0f281e703d207ac0f681f90212085410c810f043a044c110811702360484093812d0076080c12e817109ba063413f8199033e0a44109842b084a08240fa847104e608c402f8183012205ec03f817304be05940ae8155029a0514120823903ee0dac20b848e89db000400580090026000c006800700220014007831d063e0c84191829505460cb4197839b073a0c94193833306e6005401681e503ce07a40f581ed03f2042410a8219021e08740898221022e046c0908127025a04cc09c823d028205240a8815902c200ec0de84eb020604140b1825502b6093c0a9814b0286091411f813b046e08c40fb81f506da0dbc1f4840f084a0ff41f9839707ca0844104820307c20bf412d821302de0a440bb819f02fe0664137827f031609dc0c6827d09ba09c40cb828504c606040ce820504d20a3c10381af036e0e8427684ef020e072c07e836b091e02ac06780b501aa025c05e84f103fe0c0421f846308820abc18281d7057e080410581fb071a0f041d1849489e313ac08283cf07121212277c00505fe0c0c23144ed8002002c1938373002a009c0de84eb020604141e58309060e083c0ff83d507120e94242807d012e03d404880b501f201ac05180ef08de12bc1c581d1095513ae08080fe89d3000400580090026000c006800700220c7418f832106460cb4197839d064a0c9c199837303ca079c0f481eb03da07e408482150432043c10e81130442045c08d8121024e04b40998139047a05040a4815102b2058401d81bb051a066413f818d09ba05c4274816302b6054c0a58143047e04ec11881f5084a0fcc1cb82130412080c148825b051605bc0cb817704fa05fc0c5826e89d3000c006832f02d209740b7820302ee13a40bf44dd82f213740c044e98012004c0038011073a00ec21383f504260824148826f0516062c0cb827c89cf000400580090026000c006800700220014197833107360e74192832706e6009c1f0840d05fa0c0c109842b084e1094104820308e209cc12e805f0196060c04880d502f609ac042808d017e05cc132820704be08140b282ff04a2118c1e58309060e083c0ff83d307aa0e241d284d3095e10840e884aa89cb00240098003001a001c008832f07360e7401d81bb082a10bc1ff83c70792080c103820904ba05c4135818304e6063c0c98199033e0a34148821107c2084a271c0090026000c006800700220cbc1ce83f3072e0824101827104ba06040bc817089c300240098003001a001c008832f073a0e7c01d81bb02d2098c0bc818109ba063426d820304ba09940bd818309be083420a83c90422082414682730332064c0c744df8012004c0038011073a00ec0dd81a1033609fc1408199031e0a3413982110826082226ec00700220e6c1ce818704e2060c104826b0756081a26dc0090026001c008839f007606ec20883ff04220834146819904fd) (q (ReplayFast.packedGroup 5 0xdb4272820d0502063c27484ed02d2138c0b781f502ee13e4118817f07560e8409d8209047e09bc13981430316060c0a5827d02f6054c0cb817302b60674277841104220bf427d44ef800600340038011065e0e7c272820d09de080a272c001001600240098003001a0c7418f832106460cb4192832706660dcc0f281e703d207ac0f681f90212085410c810f043a044c110811702360484093812d07fa13940fa81630462056c09d8153047e052c0a144ef8002002c004801300060034007831d063e0c84191832d064a0c9c199837303ca079c0f481eb03da07e408482150432043c10e81130442045c08d8121024e04b401d81bb0342066c2758103020a13dc0fb836d06de0a040c784df09d213b4272825d09c613bc0b881f501fa137411881cb031a04ec083827f047e06641438143033e052c0d1829102a606dc10984e70862084226fc001001600240098003001a001c008800f063a0c7c1908323065a0e6c1ce8325064e0ccc1b981e503ce07a40f581ed03f2042410a8219021e08740898221022e046c0908127025a04cc09c823d028205240a8803b037613ac081810509ee07dc1b6836f07c2137c0b184ed02b6093c14681530332052c13f8143048a063411f84dd0276098c09a8231040a04bc0fa812907d20fcc1f281230452082408e826f04e208940c58277030209f41348197050a081c14583af0742068c0d381b509fa123c05580cf016a035404b809f016e031c27881ff0a020f2c1ef820f06360bc422e450189d6040c27a84ff041e0c6c17b845c89ff001c008839b09fe0a9c0fd83a307b6131227fc015037a13ac08284f703ee0db40f783d908ed13f6002800f09d6040c14f84f703ee0edc1a1836b06d2082c0f881ef05be0b2c21a44df8002002c0048013000600340038011000a003c18e831f06420c8c196833107360c94193833306e6006c01781e503ce07a40f581ed03f2042410a8219021e08740898221022e046c0908127025a00ec0dd81a109d6040c082829f09ee07dc1b6836f04ba13840b8820509ba0c440c6827904fe137c0cc82870306067c146817b04d6068c1088173040e069c0d8840f0812102c12f81f508e20594118805f02ba04ec0488155047e01fc046808f029a050c26c8145048e052c0ec84070482054c09e8251046607fc0978129024608a408e822509ea112c0e1848b076e0d0c1b58369041607c40f782df059610d227ac02d09d6041427b81f706da075c15f82f103f6083c1ed84d089ef000400580090026000c006800700220c7418f832106460cb4197839f064a0c9c199837303ca079c0f481eb03da07e408482150432) (ReplayFast.packedGroup 4 0xfbc1f8841107ea0e5c1f684db042208240fa818d051a08c426e8271027605c40c0823f02d6050c0b2814b02ba054c0aa815b04a205340b18257028a091c0b484e1048205bc102813d02ee09a4188823302fe081c097822d04de0ebc1d08129031609dc091822904fa04740cb8285044a0a2c0d181a7036206d40dc84fd09ee0f7c1e784ed03fd13de000800b000e0044007839b064e0ccc00a802d006606f42758103020a13dc0fb836d06de139427484e303fe0e241d284f309620d4c042809b01ca024405a80e700ca028c05380dd090613fc2628355041e0774237831b03ae116a271c0070022003c1cd801b09d6041427b81f706da0dbc27684e30396041c16184f5089611340e182dd0576122c10581fb01560f041d180b5013e131227ac02d03ae0afc16084f503f60804046838d0716024403684b489c70024009800f007213ac08284f703ee0db41b784e9084603ec07e830b062611940f18317063207cc100835506e20f5c25d848f00da024403f44ed89d6040c274820f06360bdc178845c89d3000400580090026000c006800700220014007831d063e0c84191832d073a0e7c192832706660dcc0f281e703d207ac0f681f90212085410c810f043a044c110811702360484093812d007606ec0d0819b09d6040c08284f703ee))) (q (ReplayFast.packedGroup 2 0x58401d81bb0342066c272820d050213a4275820304b605bc26f817f02ed13ae000800b0012004c001800d000e0044007831d063e0c84191832d07360e741cf8325064e0ccc1b981e503ce07a40f581ed03f2042410a8219021e08740898221022e046c0908127025a00ec0dd84eb020a139410684e907c2) (q (ReplayFast.packedGroup 1 0xcb4197839f064a0c9c199837303ca079c0f481eb03da07e408482150432043c10e81130442045c08d8121024e04b40998139047a05040a4815102b2) (ReplayFast.packedGroup 0 0x10016000c006800700220c7418f83210646))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_0 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_0).2 = 0x10000000100002000000000001201008100000080000000010500000081010220 := by rfl
theorem last_0 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000000100002000000000001201008100000080000000010500000081010220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_0 ok_0
set_option maxRecDepth 65536 in
private def pr_1 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x3c405a80d501f2026404f80cf01a603ac262848b07960f7c1e781c309f613f4137817f02ee05bc1308169040a058c12784f503fe01340d8805109d2012c0cb828304fa083c27582f105ea116227ec007000a00dc0c5827704fa065c142819d09be083c0d981b509fa078416882f508be0bb422844fd84160eec26544fb854a005401281bd039e124c24f837f055a07f227cc001001600240098003001a0c7418f832106460a5c196832f064a0c9c1998373002a00940f281e903d607b40fc81090216085c086821b0222087c0de84f1020a056c128816302d209740b78263040605dc10283ef08220fb41f5817f056e09bc0c5827704fa065c0ce84df034a06c40d984f9047e04ec11b823103ee04b41b681270242046c11181ef09ea073c16c820b077e132c23b80d301aa02da27ac00b052e005401681bd09e204142248447058a075c0ff8389074a12b404d80b50146029c237833708e913e60038011000a0a941cd803309e204140a18247029607ec12583a309f2112422384f5058a030407281ff01aa039c1e780d101ba13140ee83c104160b4422784db05c6127a27cc2a5002a00940de81cf05720b6415e849f041607f404c83c106fe02d4056849289ef000400580090026000c0068005001e0c8c152832f06e607e42788343068a139c11f81430296054c0ad816302d205bc0bb817f04de062c13e8197033a139413f84dd04ee05c4131816b04ba08140b28203056e057412883ef08220fb41f581550496137c0a681a50362091c0fd83a309b6128406880d5018213d415c82d9020e082c0e583b501f913d601684f1020a112422382c503ae07fc1c484ac89b700041498025039e0e1c21982a903f91396000800b0012004c001800d065e0cc41928327005e00ec0dd81a109e204140cc8287033e138c0d1840d0822102c27281b1040611c40ec840704be017c0b28091011a136a273c0010016000c006800f063a0c7c1908297065a0c94193833303ca07a40f581ed0212042c10b810d0436044410f813b046e08c40fb812d06d2049c0f781210236088a26dc02d09e204140ad825102c607fc12e817104ca05e41028181056e112c224827103ae0bc416c8279041e082c1e983dd09a113be000800b0006003418e831f06420a5c1968325064e0ccc0f281e903d607b4084810b042e043410d8111043e13c4082813b046e08c40fb812d06da13bc09381ef0242046c11144f38002002c0048013000600340038011001e0c7418f832106460a5c196832f06620e6c1ce839f064a0c9c199837303ca07a40f581ed03f204240858217021a086c088821f007606ec0d0819b09e2041410384ed09e6082420983f50792138c1018471041a0664140818f09b6060c135817104ba058c0ad81530296050c11f813b046e08c40fb812d06da0dbc09381210236088c0f7835106d213ba279c001001600240098003001a001c008800f063a0c7c1908323052e0cb419883a7064a0c9c1998373002a007c0f281e903d607b40fc81090216085c086821b0222087c0de84f1020a13cc1ff83f509ce130c0b18071013a056c04880b502a601e403f80a90296050c11f813b046e08c40fb812d06da0dbc09381210236088c0f7835106d211d4247833f06ae071c24444f38002002c001800d000e0044007831d063e0c841918297065a0cbc198839f064a0c9c199837303ca07a40f581ed03f204240858217021a086c088821f09e20414101847104b6032c0b780d504d2030c0c08271031a13cc271819904fe08341e484e702c6056c0a9814b028608fc09d8237046207dc096836d06de049c090811b044607bc1a8836909dd13ce000800b0012004c0038011074e0ccc1b984150826130a278c10101fd139e000800b0012004c001800d000e00441978331074e0c94193833306e605a40b78269030209c40c684e7040611c412e80cb02e2035413580c30306130c1398415031e138c0cc819289df000c00682970662005400f81bd00be024c04880b500f201fc0548475091e0cfc1ab81c7091113b6000800b0012004c001800d000e004419883a7064a0c9c1998373085e10ac21384c308e2030c06a80ca89d700040058003001a001c008800f063a0c7c1908323052e0a94196839b064a0c9c1998373002a07940f481eb03da07e4084810b042e043410d8111043e06f40c5827504de082c0bf83c302ee099c0b7820702d20e840b1815b02a6052c0a18245047e07ec09d823707760f0411881f7099604b41b680d3024e035409080b7023611dc11181ee89d3137c0ce44e78012004c0038011073e104421383ff09c608340cc827e89cb000400580090026000c006800f06620c941938411080a102c26c8471011e024402f44e38012004c01d81bb033e0a34148821107c2084a270c0010016000c00680070022003c18e831f06420c8c14b82a5065a0e9c192832706660dcc00a81e503d207ac0f681f90212042c10b810d0436044410f81150232047c092812b026204dc11d81bd0282090c11e81fb027208d409981f7025a0db4247812700fe033c090809101aa046c03880b70446130c0f783a1075211da26fc0090026068c147828b04260f8410844dd800e00441cd839f02f209ac0c0820704e20f1c0c6827f0419136e0038011073a0e7c0c38273031a082413f83c90419) (q (ReplayFast.packedGroup 6 0x85c086821b0222087c08a8119023e0494095813109ee05840ac815102920504278823d027208d409981f7025a0da409381ef0242046c11144f78012004c001800d000e0044197839b073a13dc10384f307e60e5c27682090406063412d827102de060413444f38002002c001800d063a0c7c190832d064a0c9c19981e503d207ac0f681090216085c086821b0222087c08a8119023e049409584f703ea13cc11744ed8012004c0038011073e13b420783fd09c608340cc827e89e3000400580090026000c006800f063a0c7c1908323065a0c94193833306e607940f481eb03da07e4084810b042e043410d8111043e045408c811f024a04ac09884f1020a050411e8139046a08bc0fb81f506de0fa41fe83f309c113b6004801309ee109427644f78002002c0048013000600340038011001e0c7418f832106460cb41978331073a0e7c192832706660dcc016802f03ca07a40f581ed03f204240858217021a086c088821f022a046408f8125025600ec0dd81a1033613c408283af07560f1c1d08209041a0a040c78273030605ec0b984f7084e1094218820303ea11c412f822f00be024c0b28139012202d40ae823d00f202040418085011602bc0aa8141029a052427384e50296054c0ad825102c609740b8826509ba08140cc82b7033e0a340d182110362136c224844703b20c040eb81ff07120e941e784b289b700940e784da89cb00040058003001a0c7418f832106460a5c152832d064a0c9c1998373002a07940f481eb03da07e4084810b042e043410d8111043e06f427881050286091411f81fb027608dc11881f7025a0db409381210236088c0f783a908ed136e15284f105720af416c8107039603f426d820b04f209c40c0817902e209740b1815b02a609240a581fd048a0df420d81fb06fe129226dc41d0999139e000800b000a003c19182a506e6005401681f9007606f40dd8343068a139c11f8143048e052c0fd815304960e8c0ad816304ba05c413284dd040a066415b819f051a068c10881a50362136c272844908960af40eb81fd06fe1242272c02f03b20bfc24e44f78002002c004801300060034002800f063a0c7c1908323065a0cbc192832706660dcc0f281e903d607b40fc81090216085c086821b0222087c08a8119023e04940958131026e08ec09f8147029e055c0af84f109ee0f9c1f4840f072e0f941f184e30406066412c827f09ba05b40b8817504ba05f40b1826d02b6054c0a58143047e04ec09a812f025213941a184ef01fa072c08384fb09ea13f417184f903e20b9426f8453056e06cc10284e904c2065c0bb827d02fe062c13744f98002002c001800d001e0c7418f8321052e0cb41928327066607940f481eb03da04240858217021a086c088821f022a04641138229024e046c0968223026607bc11b836903ed137e000829305320b94219845300b2017402d44fd8002002c001800d063a0c7c1908323065a0c94193833306e607940f481eb03da07e4084810b042e043410d8111043e045408c811f024a04ac0988137047604fc0a3814f02ae13f4105820504ea09dc15b827d04de065c142817f033a137c0bb81b102de096c0b08253049a13e227ac0010016000c006800f063a0c7c1908297065a0c94193833303ca07a40f581ed0212042c10b810d0436044410f83b7076607dc0f78237044604cc08d812d024e048227ec0010016000c006800f063a0c7c1908323065a0c94193833306e607940f481eb03da07e4084810b042e043410d8111043e045408c811f024a04ac098826104c605dc12d817f02c209bc0ac827702a2082c0a483b7028207dc11e823489f700040058003001a003c18e831f06420c8c1968325064e0ccc1b981e503d207ac0f681f90212042c10b810d0436044410f81150232047c092812b02620ae416a820504c2098c0bb825b02fe0584137815904ee05441058149076e05040fb823d046913be000800b00060034007831d063e0c8414b832d064a0c9c19981e503d207ac0f681090216085c086821b0222087c1b5834d03ee07bc11b82230266046c096812702411396005802509e20414270814902a209240ac824f02c2095412d816f04c605dc102817f056e09bc0c5827704fa065c142819d09be06c427c81cf05720b6415e8107041607f40e580fd06fa0f14266808b0122018c034848106ee129227cc003001a0cc400a802d005e06f427881050892111c0ec81d7058a07fc1c483a5079e12cc04d80ef016a03e405180a501ea12141b683d308e6083c23682f30716080227bc001001600240098003001a003c18e831f06420c8c1968331064a0c9c199837303ca07a40f581ed03f204240858217021a086c088821f022a046408f8125025613c408281f5045e04e411e8141029205440ac816102ce05b40ba817d04da062413d84f709f2066427284e302a61044202814b08e2050c11f84ee89f3000400580090026000c00680070022003c18e831f06420c8c14b82a5065a0cc41cd8325064e0ccc1b98015003607940f481eb03da07e4084810b042e043410d8111043e06f42788103020a09fc26e817102d605940ae8155029a13e40a982490296050c122823f03f604ec11b83a3046207dc096836d06de049c277812108e2046c1f7841107da0fac11184e303de0ea423b80a7016e) (ReplayFast.packedGroup 1 0x10016000c006800f063a0c7c1908323052e0cb4192832706660dcc0f281e903d607b40fc81090216)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_1 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_1).2 = 0x10000000140002000000000001201008100000080400000010500000081020220 := by rfl
theorem last_1 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000000140002000000000001201008100000080400000010500000081020220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_1 ok_1
set_option maxRecDepth 65536 in
private def pr_2 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x130c1d4847689cf040407f44e18012004c001800d000e0044197839b073a00ec0dd815102b205840b3816d02ea05f4270820908260fd41d584e70422080c1038311051a096c102819904c6136c0c1826a89c3000400580090026000c0068005063a0c7c1908323065a0c94193833306e607940f481eb03da07e4084810b042e043410d8111043e045408c811f024a04ac01d827304da060c0c4817b04f606542708291033e13940cc820504fe0b24163818d04e206040bc817109de1044213839707da08440fa8289051608bc0cb813904fa08f427482d109d913be000800b0012004c001800d000e004418e831f06420c8c152832d065e0cc41cd8325064e0ccc1b9801503ca07a40f581ed03f204240858217021a086c088821f022a046408f8125025606f4101825b04ba05bc0b1825502ee09a40ad820102fe081c0a9824904de052c0fe818b071e09f40cb828b0422103c0fa8471045e017c09c8091047a020412281fb07460e541c3849089c3000400580090026000c006800700220c7418f832106460a94196832f06620e9c192832706660dcc00a81e503d207ac0f681f90212042c10b810d0436044410f81150232047c092812b007606f40dd84e10406096c27784e7042610bc212843103ea11c4108822f00be032c1468139012203540cc823d0102030c13f84c3031a09c40c0817902e2098c12e820502c6095416482c702b608040a98249029607f4122838f03f60e8c1ca8387092113be000800b0012004c001800d000e004418e831f06420c8c152832d06620e6c192832706660dcc00a81e503d207ac0f681f90212042c10b810d0436044410f81150232047c092812b007606f40dd830f061a0c44102826304ca05e4135825d0302081c0b1825509c6056c100819902a60924146814b03fa08441c7840f03ea11c4117805f0272024411e8081048a07ec1d18395070e1242270c001001600240098003001a001c008831d063e0c8419182a5065a0e6c192832706660dcc00a81e503d207ac0f681f90212042c10b810d0436044410f81150232047c092812b037a109c1cb83ed09c2084c0fa8181061e0c34188822f02f2081409c826104c608f41348169040e058c12a815b0402054c124838b029607f4122838f03f60e8c1ca8387092212d4040809100d913b6000800305260acc158828b09ca065c102827d05920b1c18884e904260b6414781a5086513ae0048013000e00441cd839f007613ac106842f078e084c103829104d2067c0c0819904e2064c0c6818f032209cc0cb8183033a1374147820505920b1c17f84ec89d700ec0dd81a103360a040c7827309d6060c0bd44eb8002002c0048013000600340078331064a0c9c0a8815902c2096c0b7817702fe09bc0c5827d032e0674275820505920b1c17f84ed03460a3c0cf82130332109413f8471031a09dc02f8271041602440c083c3011605e40b8825d02c6056c12481fd077a107c26644ed8002002c001800d000e004418e832305260a8c152832f05660e74010802d035606c40db843b088a118c0e4843903ae0c24183803d0886011c02144eb8002002c004801300060034007831d063e0c84191832d06620c94193833306e607940f481eb03da07e4084810b042e043410d8111043e045408c811f024a04ac01d826504c609740bc81630302056c27181530332052c0cf8143052208fc109813b084a07d4238822f0462017c11b812d012207dc093807f06da0dbc113848f082e07c2274c00700220a941cd8015037a062c13a826f041605fc0bb826702de081c0b4816304aa056c100815304920e2c0a581fd048a0e3c1de81fb072a0f0425a849700da024404044e78002002c0048013000600340038011063a0c7c1908323065a0cbc1cd839f064a0c9c199837303ca07a40f581ed03f204240858217021a086c088821f022a046408f8125025600ec209842b07ea0fcc1e483ab0422084c10181f5041a081c148822f051604e40cb823d04fa05040c58149030a05440c0815904d205840b7825a89cb000400580090026000c006831d063e0c84191832d065e0c94193833306e607940f481eb03da07e4084810b042e043410d8111043e045408c811f024a04ac0988137047604fc0a3814f02ae057c0cf819904fe0634138818102f2098c272820304b2096c130816102ee05640bf815104de05240c5814104fa08f40cb8139051608bc108840f03e91396000800b0012004c001800d063a0c7c1908323065a0c94193833306e607940f481eb03da07e4084810b042e043410d8111043e045408c811f024a04ac2088397042207d4145822f032e04e413e823d03160504137814902fe05440bb815904c2059c0b044e3800e00441cd839d04fe136c0c6818304e209ac10483ab040d13860048013000e00441ce803b037610441fa821104120a34138819904fe063226fc0090026000c006800700220cbc1ce803b037610541ff83c90422080c104828d09ba06640c18193031e09ca26ec001001600240098003001a001c008831d063e0c84191832d07360c94193833306e607940f481eb03da07e4084810b042e043410d8111043e045408c811f024a04ac1fe83c703ea081c117826b0272098c11e825b028205840a4815902a1136e0038011073a0e7c0c38273031a082413f83c90419) (ReplayFast.packedGroup 6 0x84c10481f5052208bc0cf8139033208f413f818d04e206040bc817102d605940ae8155029a13a416382b5040a0984131826902d2081c0b1825502b608040a9838b0296050c122823f03f604ec1c68395074608c425a812d00da049c04881210102046c24a8223075207ba274c0010016001c00882a507360e9c199837309b605240a8815902c2059c2748207098609a404e816f04c202d40b482050162058c12a82c902b608040a982490716052c0fe8245071e07ec1ca84b489d300040058003001a003c18e831f06420c8c14b82a5065a0c94193833306e600540f281e903d607b40fc81090216085c086821b0222087c0de84e7020a136c0a483af074213a4102826302d2058c0ad81530492052c0fe8143048a08fc0fd813b046e0e8c1bf8387046207dc096836d024e048408d822303de0da41d48477092603c407c80ea89d300040058003001a003c18e831f06420c8c14b82a5065a0c94193833306e600540f281e903d607b40fc81090216085c086821b0222087c0de84e7020a0b24274816902de05dc0bf826f031609dc13e8197033a0a3c0d284ef0416138c0a581530496056c0fe8257077a08041c5838f09d607ec123823f027608dc11881f7025a0db41db81270242046c11181ef077e132c23b80d301aa02da275c2a5002a06f41d183c1072a124c25a8081012201b2271c0010016000c006800f063a0c7c1908323052e0a941968325064e0ccc1b9801503ca07a40f581ed03f204240858217021a086c088821f037a139c0828143048a08fc0fd813b046e0eec1e0823103ee04b41b683b7024e132c09080d30236035411180b708ee07ba274c2a509b605240a8815902c60954274815b040202040a98249071602440a581fd00da09141c784b5072a07ea272c001001600240098003001a001c008831d063e0c8419182a5065a0cbc198839b073a0c94193833306e607940f481eb03da07e4084810b042e043410d8111043e045408c811f024a04ac01d84db029205440ac81610406096c0b7817702fe139410483fb08560fcc1d583f7042607d42388207052208bc0498269033e04e405a8181033208f4057818504fe138c0c5827702e2098c13e825d040a065c0b1825505920b1c0ce815b04020a3c0a98249034a052c0fe84ef048a0e3c10581fb0776129a272c001001600240098003001a001c008831d063e0c841918297054a0cb4198839b064a0c9c1998373002a07940f481eb03da07e4084810b042e043410d8111043e045408c811f024a04ac01d81bd09b605240a8815904e609bc0c1818b02f609f40cb819d09ca0b1c15a820504c609940bc826b04ba0604103816304aa138c0ad82010332054c0cf814b0522050c109823f084a04ec0fa8471045e08c402f8139025a024411e81270102091409081fb02360e8c1c68395044612541d481ee89cb000400580090026000c00680070022003c18e831f06420c8c14b832d07360c94193833306e607940f481eb03da07e4084810b042e043410d8111043e045408c811f024a04ac098803b09ce041426d814902a205642728205059213ac1f383e9084a0ff41098291051e067c0d2819909de09fc0c6827704e2082c0c083c302f209a40b8820704ba0e840b1825502b608040a982490716052c0fe838f077a13b411e8139046a04cc0fb812d06da0edc093848f0242038c08d80e70446037c0f783bf099513b6000800b000e0044152839b064e0dcc01384e7020a13a41228081015a07ec04880b507460e541e0806b00da027c25a84c503a20f3c25444eb8002002c001800d000e004418e831f06420c8c196833107360c94193833306e607940f481eb03da07e4084810b042e043410d8111043e045408c811f024a04ac01d81f508e208bc02f80cb0272024406a823d0102022c06184eb04260a440cf819904fe0634138818102f209a40b8820704ba13a2275c0010016002400980070022003c1d3833306e610bc21584c3075e13a412e817102f2060413884e304f206640cf81a3034a13bc275820a89d30a9400a81bd09b605240a8815902c609540ad820102a609240a581fd048a0e3c0fd83a3070e0e5424844eb8002000c002800f05260acc15884e709d60d0c1da843301fa0ae408381ca89d7009427384eb039e0ae42668107083a03f40e544eb8002000c002800f05260acc15884e70206041426d814908660ce414d84eb01f6041c0e544ef8002000c002829305660ac416882d908651396000800b0012004c001800d000e004418e831f06420c8c14b82a5065a0cc41cd8325064e0ccc1b9801503ca07a40f581ed03f204240858217021a086c088821f022a046408f8125025600ec0de84db0292098c132817904d609740c0820702c6138c0ad819902a609240cf814b03fa0a440a18213047e109409d81f508e208bc118805f027204b4048823d024e0204122812103f6046c1d1837f070e088c24983a903dd136e000800b0012004c001800d000e0044007831d063e0c841918297054a0cb41d38325064e0ccc1b9801503ca07a40f581ed03f204240858217021a086c088821f022a046408f8125025604c409b823b037a139c0828141048608f40fd8139046a04cc11781f7025a07d41b6836f024e0fa41fe83f30242046c11181ef06d20d44247807f019e024406a8071016e)) (q (ReplayFast.packedGroup 3 0x7f41c784b889bb00240098003001a001c008832f073a0e7c01d84e7041a10bc1ff83c90406082426e84df03060f841398213031e0a440c9819f033113860048013000600340038011065e0e741cf803b09ce083421783ff0792080c10482c7061a081410984dd0522060c0cf82730332064c0c744e78002002c0048013000600340038011000a0c7418f832106460a5c152832d07360e74192832706660dcc00a81e503d207ac0f681f90212042c10b810d0436044410f81150232047c092812b007606f40dd81a10336139c08184db029205440ac816102ce0a040c784e107c2103417e84e5084e0ffc1fa839707da) (ReplayFast.packedGroup 2 0x1001600240098003001a001c008832f06620e6c1ce839f064a0c9c01d84db029205440ac84e7041a100c21783ff07fa0f1c1e48401040611c41038209012602d405884e109ba0814164831104260a440cf81990326063c139818304d605c412e816304aa056c10082490716)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_2 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_2).2 = 0x10000000140002000000000001201008100000080800000010400000081020220 := by rfl
theorem last_2 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000000140002000000000001201008100000080800000010400000081020220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_2 ok_2
set_option maxRecDepth 65536 in
private def pr_3 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x42c10b810d0436044410f81150232047c092812b007606ec26f820d09d6041427684f7085a10a4212843103ea11c4108822f00be0a3409c8091033208f403f808b04fe0504273814904ee0544137815902fe05840bb816f04b513de009800d001e13ac08284f707ce101427844f78002002c0048013000600340038011063a0c7c1908323052e0cb4197839f064a0c9c199837307e207940f481eb03da07e410181090216085c086821b0222087c01d81bb09be0834275810509ee082c27c83e9081e0844146819904fe0634138818102f205c412e816302b6054c0a58143047e13cc099812d024e048408d822303de0d6427a44f98002002c0098003001a0c7418f832106460a941968331064a0c9c199837307e200540f281e903d607b40fc81090216085c086821b0222087c08a8119023e049409581bd03ea11c4117805f0126024405a8081016612fc2608399077a13e411f824703f60e8c1e0849289f300040058003001a0c7418f8321052e0cb41928327066607940f481eb03da04240858217021a086c088821f09d6041409d8237046207dc096836d024e13d409081ef0236088a27bc0010016004c001800d000e004418e831f06420c8c152832d065e0cc41cf8325064e0ccc1b983f1002a07940f481eb03da07e410181090216085c086821b0222087c08a8119023e0494095803b037a06ec0d0819b09be0834140827904e206040bc817104ba058c0ad81530296050c11f84f703ea11c4117805f012604e404880b5047a02040598245097e13040fd8399070e0e541d1849089ef000400580090026000c00680070022003c18e831f06420c8c14b82a5065a0cbc1cf8325064e0ccc1b983f1002a07940f481eb03da07e410181090216085c086821b0222087c08a8119023e04940958131026e08ec01d81bd0376137c10684eb020a0fa42078211051a066413f827709e609bc099817f025a05dc093816f0242096c08d8161044605640f7815106b205240a08243047a07ec11a83a903ee0da42478477019e035405b44ed8002002c0048013000600340038011001e0c7418f832106460a5c152832d065e0e7c192832706660dcc1f8801503ca07a40f581ed03f2080c084810b042e043410d8111043e045408c811f024a04ac0988137047600ec0de84df041a13ac08283e1081a13b4138818102f205c412e816302b6054c0a58143047e04ec27782130522067c0cc827f09e20f9c1f484f3026604b409381210236088c0f7835909ea082c13b826f02fe05dc0b7825b02c205640a881490282090c11e81fb046a0ea40fb8369091e11dc06780d5016d13d60098003001a003c14b833107e200540de83b3077e11dc03c80b70122035403780d3097e0ef426544f38002002c0098003001a003c19182a5065e0dcc1f881f9040613ac0828139046e08f40fb8141048a0db40a481fb02a205640b0825b02de05dc0bf826f04ee082c1db83c10776123c26580e301ce037a278c0010016004c001800d06620c9419383f109be11c426b80e901f203da277c001001600240098003001a003c18e831f06420a5c1968331064a0c9c19983f103ca07a40f581ed0212042c10b810d0436044410f81150232047c092812b09d60414214842503ea11c4117823100be08dc096809103ee049c03f836d06de0484247811b06d2088c0f744ed8002002c0048013000600340038011063a0c7c190832d06620e7c192832706660fc40f281e903d607b4084810b042e043410d8111043e045408c811f024a04ac01d81bb0342066c26f820d050213ac082818d04f209fc0cc819f0522084c2168429084a07d4238822f00be024403f808b09cd13ae08080fe89d3001401b81e105a20c1422782e908a5139e000800b001e0c8c152837303f2082c27381fb048e08fc11b81f706da0dbc1db848e89cf0f041dd84ce89cb004c001800d000e0044152832f073e0fc40128203007606ec0d0819b09be083414081cf09ca0814131826502f209740c0816309c609c40ad82d704f2054c105814b099e09141e081fa89cb004c001800d000e0044007832f073e0fc4101803b037606840cd84df041a0a0415c82d9057a041c271825d02e205e40c0827104f2082c26683b501fa072c07f44e3854a00540168033037a058c12a815b02a609240a581fd048a10640fd820107460dfc249849103ba0f6c0eb820f05f6116a26fc001001600240098003001a001c008831d063e0c8419182a5065a0cbc198839b073a0c94193833306e60fc401581e503d207ac0f681f9040604240858217021a086c088821f022a046408f8125025600ec0dd8415085e0ff41e383c903ea11c41038209045e024c09c80b5047a02c405984bf098207541c5839909be0e540fd82450296054c0ad816304ba05c4135818304e6063c0c98199033e0a34148821107c2084a270c0090026001c008839f007606ec20983c909ba08441068183051a061c0cc827f0319137e00980110806100425b44dd8002002c0048013000600340038011063a0c7c1908323065a0cbc1cd8325064e0ccc1b983f103ca07a40f581ed03f2080c084810b042e043410d8111043e045408c811f024a04ac1f983ab03ea081c117826b0272098c11e825b028205840a4815902a1136e0038011073a0e7c0c38273031a082413f83c90419) (ReplayFast.packedGroup 6 0xdcc1f88017004607940f481eb03da07e410181090216085c086821b0222087c08a8119023e0494095803b037606840cd84df041a0a040c784eb09da081c27484e507f20fec20983f307ee07d4238822f00be024c09c8091016a08f404580af0166050425f84c1029207341cc815102b2058412d816f04d206040c2818b04fa065c0ce84e107c2084c148828f033e06940cc827f09b609dc0c1820b09ba0ef410284a3099a0adc1be81bf068603f421981cb0572041a270c001000e0044002800f05260e7c00b803b0376137c10684eb09ca0844270828d051608140cc81a3056e09fc0d2827704160ef425184cd06fa06fc1a180fd0866072c15c810689cb001401b84e903c20b4427244e98002002c004801300060034003801106620e9c192832706660dcc1f884df09da10ac21284c308e2030c06a80ca89cb000400580090026000c006800700220c7418f832106460a4c196832f07360e741cf8325064e0ccc1b983f103ca07a40f581ed03f2080c084810b042e043410d8111043e045408c811f024a04ac01d84df041a13b410384e50412104c1f981f5045e04e411e8141029205440ac816104b605bc1348181030a062c13e8197033a13a410884e1051608140d18291056e0b640d281b30372084c219831505421144175846489d30024009800700220e7c01d81bb0342066c26f820d0502063c1f0821305220a3c0cf81b3033213a426d82d90306137410244e58002002c0048013000600340038011063a0c7c1908323065a0cbc1cd839f064a0c9c199837307e207940f481eb03da07e410181090216085c086821b0222087c08a8119023e04940958131026e08ec09f8147029e055c0af825902da00ec0dd81a10336137c1068281031e13b4103826702fe09cc1378183031609ac13e8171032e09740ce816302b6054c0a58143047e04ec27284ef07c2084c148828f033e06cc0cc84e904fe0b640c6820504e209840c0826889cb00040058013000600340038011001e0c7418f832106460a5c152832d06620e9c192832706660dcc1f88015004607940f481eb03da07e4084810b042e043410d8111043e045408c811f024a04ac0de84df09d6040c08284ed03ea11c4117823100be024c0658139046e04b404880b501aa08f40fb812700ee01e405780b3018609141b68121097e130426181fb023607341c5839907f60fdc1c38395044611bc25181ef069e0cd41b4847489df000400580090026000c006800700220c7418f832106460a94196832f06620e6c1cf83a7064a0c9c199837307e2005401981e503d207ac0f681f9040604240858217021a086c088821f022a046408f8125025604c409b823b027e051c0a7815702be096401d81bd0376137c10684ed040e103c1f9821109860a3414584ef00e202740cc81a30522096c04880b504fe06cc1098161010202cc0c6831502b212fc260827102a20e640c0814904d2090c13081fb040a0e1c1ca82d9092e077422844ed8002002c0098003001a001c0088005001e0c7418f832106460a5c196832f06620e741cf83a7064a0c9c199837307e20054011803703ca07a40f581ed03f2080c084810b042e043410d8111043e045408c811f024a04ac098803b037a06ec0d0819b09be0834140818f09d604141d783ab07420824139818302f605cc12f816502ba05540a684ed03c20b4427284e3047a04e411a8133045e07dc09681f506da0dbc09383e907c60484113811b044607bc1b4848f00fe02ac0678091016a0354034806f00e6025405b84bf098211ec23a81cd07320cfc19a80fd03e2072c1728107098e0e041bd84a289c7000400580090026000c00680070022003c152832f06620e7c192832707e200bc10184df041a13ac0828141029205440ac816104b605bc0bb817f04de062c13e8197033a138c2778211081e1014205847100be024c04880b50102023c05984d9097e13040ec839909ee07ec122814b02a6056c0b1825d02e209940bc820503020adc16c8271089206340d8827f0346067c0cc44f7854a00540de83a3070e0e5424844ef8002000c003801105260e7c01d81bb09be0834146828b0332068c148827f034a06cc0dc8213031a0c54138818102f2098c10282b705b210cc22882a105d61192271c0090026001c008839f0076137c10683e104260a44147819f03660664274827f05b20634102827104c606040bc44e58002002c0048013000600340038011063a0c7c1908323065a0cbc198839f064a0c9c199837307e207940f481eb03da07e410181090216085c086821b0222087c08a8119023e049409584df041a10b42118425086207d4238822f00be04e4048823d0102022c0a0814902a205640b0825b02de05dc0bf826f031609f427284e304ba058c0ad81530296050c11f813b09dd138e0038011073e137c106817104ca05e4102818105b209c4274818d036609fc0d1819f0331139600080090026000c006800700220a4c152832f073a0e7c1f88203007606ec26f820d08c2084401f828d008e06641428041008a09fc272818d04e206040bc817104c609741028163056e056c219815304920aa40a581fd09c609141c381fa89db000400580090026000c006800700220c7418f832106460cb41978331073e0c94193833306e60fc40f281e903d607b40fc82030212)) (q (ReplayFast.packedGroup 3 0x32c238840f09d609fc0cc819f051a0a4410883e1042513ae000800b0026000c00680070022003c18e831f06420c8c196832f06620e6c1ce83a7064a0c9c199837307e207940f481eb03da07e410181090216085c086821b0222087c08a8119023e04940958131026e08ec09f8147029e055c0af825902da137c275810509da081c133817f09ca138410484c304de01c4061809101aa01fc065847107ce0fa40c6827704e2082c0c0826902de096c0b0815902a205240a0823d046a07dc1b683b7091d1386000800b0012004c001800d000e0044002800f063a0c7c190832305260cb4197833107360e7c19283270666) (ReplayFast.packedGroup 1 0x1001600240098003001a001c0088331073e0e9c192832706660dcc1f8803b0376137c10684ed09d2138426180c301aa)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_3 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_3).2 = 0x10000000180002000000000001201008100000080400000010500000081020220 := by rfl
theorem last_3 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000000180002000000000001201008100000080400000010500000081020220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_3 ok_3
set_option maxRecDepth 65536 in
private def pr_4 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x3103b5)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_4 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_4).2 = 0x80000000000000000000000000000000800000000000000000000000 := by rfl
theorem last_4 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000000000000000000000000000000800000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_4 ok_4
set_option maxRecDepth 65536 in
private def pr_5 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x7741d483d9077e07cc0fd820f04160be416d82ef05ca0b4c22d84510096014402744e18002002c002800f064a0ccc1bc80a7016e02d406a8095019211ec19d8479067a138415584f109e606b410881a30515138e000800b0012004c001800d000e0044002800f06620e7c192832706560de401284f5020a137c10680fb03e2072c19e833f020e13dc23a81fb00f202dc04880d500be0324238846909c2104421381cf077213740cc827f04ee082c17382e305c2115c0d981a3051e0a2c10983e1042113e6000800b0012004c001800d000e0044007831d063e0c84191832d06620e7c192832706660dcc19581e503d207ac0f681f90212042c10b810d0436044410f81150232047c092812b09ea040c08284df041a0f9c202836306be0d841ae83cd03ea08bc1188237025a08ac11f81270286091c09082270296046c0a9822302b609440b1825702d205bc0bb817f04de062c13e8197033a13e40f8833d09ee07ec15384e303de109c19f847108ea017c048807889ef00040058013000600340078331064a0c9c195837907460e0c23480750142024405a805f013211c41f783eb094113e60058009002600340038011000a003c1cd832b06f20074016803309ea040c14f84f905960a740e282a703f60e8c1c184ef07de109c1f683eb09ba1284142809901a202d406a80a101460304062846909ee131419481dd07b611bc21a820f03ae014c17b805700aa1162277c0010016000c006800700220014197833107360e7c1928327006613d40818105053e137c106820308e2097402f8171012205e40448181098a09c40ee818d086a09fc0d381990346067a27cc001001600240098003001a001c0088331073e0c94193803b0376068427a8103020a137c10681ef09f205e40c08271031a09fc0cc8287033e0a3426e81a30422109c0da84ef08e201e4048805e89f300240098003001a0cbc01c803b02e2098c12e820504060fbc21383ed07d6137414284f904220a2c0d182910372084c188830b0626119418d81e306320c5c107820103e60f641c58357090e13540338091011913e6000800900260014007829505460de401484f502060f84109828f035e06d40db84ef014e02d404c809b09ee0c0418381d308c6110418182bf09360e8c0fd44f783fe0e9425844f5820203fa279c00900260cac1f08213051e06b40da84f108ea13bc19f810301fa03fa278c0010016003c192833306560de401280a7016e02d406a8095019211ec23c834108d213840e7838507060b1c16781fb059a10f2277c32b006611d423b835703ba0f640f9820f05f20c2422f44e58002002c0038011000a003c1d3833306e60de41b2836d06de122c272807f01560cec04880b500e2025426183af074211ea276c001001600240098003001a001c008800f063a0c7c1908323065a0cbc198839b064a0c9c199837303ca07a40f581ed03f204240858217021a086c088821f022a046408f81250256104c21583f507e60eac26e820303ea11c41038199045e017c13f8091031a01fc0c3818304d605c412e816302b6054c0a58143047e08dc0fb836506da0dbc24544eb8002002c0048013000600340038011001e0c7418f832106460cb4197839b073a0e7c192832706660dcc0f281e903d607b40fc81090216085c086821b0222087c01d81bb0342066c1a48367069607bc0fb80fd044603fc08d81050242137c093820d025a0a04099818f046e08fc0a1814b02a6056c0b184e90412104c21583f50756137410182070332097413f8171031a09ac0c3818289d3000400580090026000c0068323065e0dcc0fc8273030605ec0b984e702ca05740aa814d028a090411c823103ea103c212839709ba080c0cc825d04fe05c40c6817904e20602273c0090026000c006832f02d6097c0b8820302f21044213818109ba09c40cc827f03191396000800b002600340038011001e0e9c192833306e60cac1bc836506da122c03f80ab01c6024405a80e700c201c404a80d70986119c1d783a1067a11ec1f1847889b700040058003001a0c7418f8321065a0c941938333065607940f481eb03da04240858217021a086c088821f022a046426d81f7046e04cc09681270242089c08d81f104460cf40f78359067e11d423e80790122018a26dc0010016001c008800f074e0ccc1b9836d091e136c03f83af012201c426144e38002002c001800d000e0044002800f063a0c7c190832d074e0c94193833306560de401a81e503d207ac0f681090216085c086821b0222087c08a811906b60dbc1b181f7047208c409681270242089c08d81f104460cf40f78351067e11d403c80b7012203540318073019211fc23481df07720e1426444e18002002c007832306e60cac1bc81f908d2119c1c2836503fa07dc12582370296050c11f44df8002002c0048013000600340038011001e0c7418f832106460cb4197833107360e74192832706660dcc0f281e903d607b40fc81090216085c086821b0222087c08a8119023e04940958415085e0ffc1fe83c70792080c23881f5040e082402f822f012201fc26e81990326063c139818304d605c412e816302b6054c0a58143047e08dc0fb836506ce0db41b7848a89bb0024009803b0376067c146829104220f8410944db801e0de41b28367091a11ec05580b50129) (q (ReplayFast.packedGroup 6 0xc7c1908323065a0cbc198839b073e0e9c192832706660dcc0f281e903d607b40fc81090216085c086821b0222087c08a8119023e049409584f5020a137c10684ed06ce07dc27281f5045e08dc11f81430296054c0ad816309d6081c274820308e20974065817101aa09ac06181830986061c209842b031a13740cc827e89d3000400580090026000c00680070022003c18e831f06420c8c196839b073a0e7c192832706660dcc0f281e903d607b40fc81090216085c086821b0222087c08a8119023e049409584f5020a137c10684ed06ce07dc27281f5045e08dc11f81430296054c0ad816302d205bc275820704d20604208842707ea1374104819904e209fc0c644eb8002002c0048013000600340038011000a003c18e831f06420c8c196839d073e0c94193833306e607940f481eb03da07e4084810b042e043410d8111043e045408c811f024a04ac01d81bb0342066c27a8103020a0a7c26f820d0502063c276834906ce0ec41a1834b09d607dc07e82a70396041c27281f5045e08dc11f81430296054c0ad816302d205bc0bb817f0756082413984e904de060c096817b024e05cc11384e703e20594165815d04a205540a6824703f60e8c1c184ef0822109c26e819904fe09dc10582df05c60b9421a84550092014402744ef8002002c001800d00220014007831d063e0c84191832d065e0cc4192832706660dcc1958379004207940f481eb03da07e4084810b042e043410d8111043e045408c811f024a04ac27a810509da0d241b38343068e0eb41a584eb03ee03f415381cb020e13940fa822f046e08fc0a1814b02a6056c0b1820308e213bc12e805f01c2102c1e783d104ca024407381ff040a0204041808701b60b0c24984bd06fe12840e4849889cb000400580090026000c006800700220014007831d063e0c84191832d065e0e741cf8325064e0ccc1b981e503d207ac0f681f90212042c10b810d0436044410f81150232047c092812b026213d408284df041a13b41b383b106860d2c27581f701fa08d40e5823d020e05040a4815102b20584207842507e60e5c26e82090406066412d827f02de06340bb827102fe06041378179031609dc131827d041608140cb82dd05be0b8c0ce844f0366068c147828b04260f8410844ed8002002c0048013000600340038011063a0c7c1908323065a0cbc1cd839d073e0e9c192832706660dcc0f281e903d607b40fc81090216085c086821b0222087c08a8119023e04940958131007606ec0d0819b09ea041426f820d0502063c276820909ca09cc0fb8183046a05ec11e81730282139c0a4816502a205740ac815502c205340a28241047213e410384c30186035406584e3081e10941cb84dd0406066412d827f02de063413482710301138e000800b0012004c001800d000e004418e831f06420c8c1968331073e0c94193833306e607940f481eb03da07e4084810b042e043410d8111043e045408c811f024a04ac27a810509be08340fa8471045e1044213823709ba08fc0cc814304fe052c0c6815304e2056c0c0816304d205bc0b444f9801600240098003001a001c008800f065e0e7c1958379003a13d408284df041a0ebc1d084f909c6071415384f7081e10941cb83e309b61374101847b0332025413f80b5031a02840568271030205e40b8825d02c6056c0a9814b048a07ec1d1838308d211ac1ba8393092113de000800b000600340088005063a0c7c1908323065a0cc4192832706660dcc19581e503d207ac0f681f90212042c10b810d0436044410f81150232047c092812b03ea08bc1188237025a08fc0938143048e089c0a581fb02a60e8c1c184f702b60cf41ba816303e20b2c14e84f109e611c4277805f07a20244040849289e7004c006800f06f20fbc1f584a089e300040058005001e0c941998379010603b404880f900c203cc23d833b08f1136e00580090026000c00680070022003c197839f06560de427a810509be08342078425072e0f941f184dd040611ec0cc8095019a09fc05a80d5031a028405680bb04e206040bc817104ba058c0ad8153029609140fd83a3070611a42358375092612441e883910909138e000800b0012004c001800d000e0044007831d063e0c84191832d065e0e7c192832706660dcc1bc81e503d207ac0f681f90212042c10b810d0436044410f81150232047c09284f5020a137c10684e307d2103c212839707c61374101847b0332096c04a827f02de02d40c68177014e09c40bf818104de05e40c5827702e2098c13e825d040a0a140b1815b02a6052c0a18245047e08dc26d8133025a08ac09381210236088c0f7835909e1138e000800b0012004c001800d000e004418e831f06420c8c1968331073e0c94193833306e607940f481eb03da07e4084810b042e043410d8111043e045408c811f024a04ac27a810509be08340fa822f046208dc096822b047e049c0a182470242089c0a5811b02a6088c0ad81ef02c60d640b4816f02ee05fc137818b04fa065c0ce84e309e611c4208842709c113ce000800b000a003c192833306560de402f80e10122039c03c807b01b211d423d833f067611e2270c00700220e7c27a810509be083426e8199050a09fc0c6827704e206040bc8263040a13c403c84e101220182278c005065600cc23a847706ae) (ReplayFast.packedGroup 0 0x1001600240098003001a001c008800f063a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_5 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_5).2 = 0x10000000100002000000000001202008100000080000000010500000081010220 := by rfl
theorem last_5 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000000100002000000000001202008100000080000000010500000081010220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_5 ok_5
set_option maxRecDepth 65536 in
private def pr_6 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x190381)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_6 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_6).2 = 0x2000000000000000000000000000000020000 := by rfl
theorem last_6 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_6 ok_6
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
private theorem unit_pin {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j15.mpr trivial)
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
      exact peel_all [17,145] _ (Reuse27.last_6 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b8,b72]) rfl
    ·
      have b8 : plus l z d 8 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 7 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
      exact peel_all [5,9,16,24,31,56,58,64,103,128,135,145,153,156,205,224,256] _ (Reuse27.last_5 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b8,b12,b15,b28,b29,b32,b51,b64,b67,b72,b76,b78,b102,b112,b128]) rfl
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
      by_cases h_111 : (∃ i,(z i).2.val=46 ∧ (z i).1≠(z 0).1)
      ·
        have b111 : plus l z d 111 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 111 = true ↔ (∃ i,(z i).2.val=46 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 46 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_111)
        by_cases h_47 : (∃ i,(z i).2.val=46 ∧ (z i).1=(z 0).1)
        ·
          have b47 : plus l z d 47 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 47 = true ↔ (∃ i,(z i).2.val=46 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 46 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_47)
          exact peel_all [95,223] _ (Reuse27.last_4 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b47,b111]) rfl
        ·
          have b47 : plus l z d 47 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 47 = true ↔ (∃ i,(z i).2.val=46 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 46 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_47) (eq.mp a))
          exact peel_all [5,9,17,24,31,56,58,64,94,103,128,135,144,153,156,205,223,224,256] _ (Reuse27.last_3 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b8,b12,b15,b28,b29,b32,b47,b51,b64,b67,b72,b76,b78,b102,b111,b112,b128]) rfl
      ·
        have b111 : plus l z d 111 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 111 = true ↔ (∃ i,(z i).2.val=46 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 46 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_111) (eq.mp a))
        by_cases h_47 : (∃ i,(z i).2.val=46 ∧ (z i).1=(z 0).1)
        ·
          have b47 : plus l z d 47 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 47 = true ↔ (∃ i,(z i).2.val=46 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 46 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_47)
          exact peel_all [5,9,17,24,31,58,64,95,103,128,135,144,153,156,205,222,224,256] _ (Reuse27.last_2 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b8,b12,b15,b29,b32,b47,b51,b64,b67,b72,b76,b78,b102,b111,b112,b128]) rfl
        ·
          have b47 : plus l z d 47 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 47 = true ↔ (∃ i,(z i).2.val=46 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 46 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_47) (eq.mp a))
          exact peel_all [5,9,17,24,31,56,58,64,94,103,128,135,144,153,156,205,222,224,256] _ (Reuse27.last_1 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b8,b12,b15,b28,b29,b32,b47,b51,b64,b67,b72,b76,b78,b102,b111,b112,b128]) rfl
    ·
      have b8 : plus l z d 8 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 7 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
      exact peel_all [5,9,16,24,31,56,58,64,103,128,135,144,153,156,205,224,256] _ (Reuse27.last_0 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b8,b12,b15,b28,b29,b32,b51,b64,b67,b72,b76,b78,b102,b112,b128]) rfl
