import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4588025))) (.fork (.fork (leaf 4211067) (leaf 4522433)) (.fork (leaf 46734412128261) (leaf 4440547)))) (.fork (.fork (leaf 4489617) (.fork (leaf 101716973625397) (leaf 138003676356763))) (.fork (.fork (leaf 83022725570691) (leaf 66526426882121)) (.fork (leaf 16084282273381965851) (leaf 56007327))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(monoC true 18 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136902151184565) (.fork (leaf 44562194537) (leaf 68723570810925))) (.fork (.fork (leaf 123710025212121) (leaf 56628540203047)) (.fork (leaf 57842559) (leaf 130303738880045)))) (.fork (.fork (leaf 141304224768221) (.fork (leaf 4506053) (leaf 118209782161559))) (.fork (.fork (leaf 42548682827) (leaf 68727329300533)) (.fork (leaf 1228109365533442170262822191216) (leaf 470490374939))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 26 52 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 97318524526761) (.fork (leaf 136903762043033) (leaf 107211444477955))) (.fork (.fork (leaf 139104396091565) (leaf 1188499817268455153417691201632)) (.fork (leaf 54516201) (leaf 931005867666333557036501762136)))) (.fork (.fork (leaf 72018749857795) (.fork (leaf 138005018271867) (leaf 130303738617901))) (.fork (.fork (leaf 125908377247941) (leaf 1198399711211152762293703704676)) (.fork (leaf 4473269) (leaf 41206341687))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 26 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 114912724033677) (.fork (leaf 4292977) (leaf 105014166282395))) (.fork (.fork (leaf 57236277) (leaf 141304358904001)) (.fork (leaf 87421576536091) (leaf 59930162339885)))) (.fork (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 56318661) (leaf 103915996946589))) (.fork (.fork (leaf 689) (leaf 123709890961569)) (.fork (leaf 113811198713999) (leaf 124806583574659))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 475457037097) (.fork (leaf 4588029) (leaf 54225993848))) (.fork (.fork (leaf 55794309) (leaf 43433863667727)) (.fork (leaf 43219853397) (leaf 772530199529286403885239697432)))) (.fork (.fork (leaf 440421933773) (.fork (leaf 66528440279127) (leaf 138005018599635))) (.fork (.fork (leaf 106113677893777) (leaf 472101184289)) (.fork (leaf 1074605100974805312646807699506) (leaf 38118957065))))) :=
  ⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 59 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 6 13 3 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(incC true 27 55 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bothC h 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 34636831121435) (.fork (leaf 120409073868827) (leaf 56728311))) (.fork (.fork (leaf 4399639) (leaf 125909316427875)) (.fork (leaf 54860307) (leaf 95119231787051)))) (.fork (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 58384713) (leaf 4440491))) (.fork (.fork (leaf 139105066770555) (leaf 130307766132963)) (.fork (leaf 452503003883) (leaf 99516876496949))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(monoC true 22 8 (by decide))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123709890928797) (.fork (leaf 911196409186092210184163819568) (leaf 4489629))) (.fork (.fork (leaf 467537224469) (leaf 67627146567755)) (.fork (leaf 673) (leaf 1143928535577249675705230409806)))) (.fork (.fork (leaf 4506029) (.fork (leaf 4424189) (leaf 4538837))) (.fork (.fork (leaf 62129454227529) (leaf 455724622579)) (.fork (leaf 25840603766799) (leaf 42817151055))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(incC true 16 32 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123710025097375) (.fork (leaf 1138971334737397541162416439372) (leaf 4506097))) (.fork (.fork (leaf 106113677910161) (leaf 470893077275)) (.fork (leaf 132503030833321) (leaf 67626072629275)))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 107213323526147)) (.fork (leaf 4243787) (leaf 102815008776219))) (.fork (.fork (leaf 141304358510783) (leaf 4563499)) (.fork (leaf 54696447) (leaf 97318390046765))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4489723) (.fork (leaf 51809779796) (leaf 56630687899719))) (.fork (.fork (leaf 4588005) (leaf 55450203)) (.fork (leaf 42145980485) (leaf 114912723574861)))) (.fork (.fork (leaf 57285435) (.fork (leaf 4407727) (leaf 141304224686273))) (.fork (.fork (leaf 62125695672337) (leaf 4588009)) (.fork (leaf 4456857) (leaf 56367819))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩,⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 25 9 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(monoC true 20 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106115691307167) (.fork (leaf 124801751244899) (leaf 62127843418129))) (.fork (.fork (leaf 100616656707719) (leaf 476933612333)) (.fork (leaf 140204578889951) (leaf 106115288719541)))) (.fork (.fork (leaf 43756789853) (.fork (leaf 94018647187587) (leaf 53926305))) (.fork (.fork (leaf 65427854778423) (leaf 139104664330421)) (.fork (leaf 123708011454609) (leaf 4440523))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(incC true 30 61 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(monoC true 7 2 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4538779) (.fork (leaf 1109271653573455062324326170688) (leaf 48453926946))) (.fork (.fork (leaf 55530505183301) (leaf 129207851573347)) (.fork (leaf 990414902064831194602836918288) (leaf 450892194535)))) (.fork (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 58384741) (leaf 4571561))) (.fork (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234)) (.fork (leaf 4571585) (leaf 49796268086))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (missingC h 16 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 13 26 4 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506083) (.fork (leaf 4538769) (leaf 55220799))) (.fork (.fork (leaf 134702591025205) (leaf 40132468775)) (.fork (leaf 138003407790235) (leaf 112706183635021)))) (.fork (.fork (leaf 4407791) (.fork (leaf 1020129090227928585098253926428) (leaf 57056031))) (.fork (.fork (leaf 15940131898786537499) (leaf 136905372803241)) (.fork (leaf 136901614280873) (leaf 44964896879))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 14 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bothC h 18 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(monoC true 24 6 (by decide))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bothC h 54 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 44535523156041) (.fork (leaf 4440533) (leaf 55614063))) (.fork (.fork (leaf 42682916941) (leaf 140202833862871)) (.fork (leaf 53565813) (leaf 1138976170883397857448144502860)))) (.fork (.fork (leaf 88521357598865) (.fork (leaf 57465681) (leaf 132503030849709))) (.fork (.fork (leaf 67626206978075) (leaf 123709622493337)) (.fork (leaf 16480603444543774819) (leaf 130307497500845))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(monoC true 16 6 (by decide))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 120407060602907) (.fork (leaf 56548065) (leaf 4374801))) (.fork (.fork (leaf 4489697) (leaf 54663675)) (.fork (leaf 4276601) (leaf 72022507954179)))) (.fork (.fork (leaf 130303739125805) (.fork (leaf 1252872095844639916863203786938) (leaf 4243837))) (.fork (.fork (leaf 51407077454) (leaf 4473317)) (.fork (leaf 623) (leaf 92918464454791))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(monoC true 11 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 121510062301325) (.fork (leaf 141304224751841) (leaf 123709622509781))) (.fork (.fork (leaf 4473321) (leaf 1010214688548219814063071363096)) (.fork (leaf 106115691372719) (leaf 42686259806)))) (.fork (.fork (leaf 113811198697607) (.fork (leaf 444985893593) (leaf 44535388905489))) (.fork (.fork (leaf 58203051) (leaf 647)) (.fork (leaf 55528894341157) (leaf 4587981))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 70] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136905641205941) (.fork (leaf 106113677861009) (leaf 57662313))) (.fork (.fork (leaf 4473267) (leaf 140203907735727)) (.fork (leaf 4440475) (leaf 464852542219)))) (.fork (.fork (.fork (leaf 48051224604) (leaf 54430859288579)) (.fork (leaf 990414902064898750246514917392) (leaf 137997233119323))) (.fork (.fork (leaf 4243795) (leaf 1247920940039705221736103870584)) (.fork (leaf 1049843277800734667185862017064) (leaf 58384725))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(monoC true 27 10 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 41 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578660475) (.fork (leaf 70926889607261) (leaf 61029808365639))) (.fork (.fork (leaf 50601672770) (leaf 134706081079523)) (.fork (leaf 99516339658901) (leaf 1079557465668652625655670014100)))) (.fork (.fork (leaf 4972718) (.fork (leaf 139103322218653) (leaf 911196409186092210184164016208))) (.fork (.fork (leaf 4571549) (leaf 57105189)) (.fork (leaf 141304358969569) (leaf 4407767))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(monoC true 24 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68727060930605) (.fork (leaf 15940171481205268579) (leaf 56187573))) (.fork (.fork (leaf 138001260109979) (leaf 45636067449)) (.fork (leaf 113809185431687) (leaf 443643552467)))) (.fork (.fork (leaf 136905775308983) (.fork (leaf 58022805) (leaf 4235779))) (.fork (.fork (leaf 4489725) (leaf 53823291506)) (.fork (leaf 641) (leaf 54428443107331))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(monoC true 19 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (bothC h 59 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(incC true 8 16 5 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),⟨(monoC true 29 10 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123709890896077) (.fork (leaf 69827109511271) (leaf 4588017))) (.fork (.fork (leaf 88521223381137) (leaf 57613155)) (.fork (leaf 132503030833297) (leaf 136904298930329)))) (.fork (.fork (leaf 4432411) (.fork (leaf 16228415060087103611) (leaf 464449839883))) (.fork (.fork (leaf 129207986053219) (leaf 448207512287)) (.fork (leaf 123709085556881) (leaf 137997098901619))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(monoC true 27 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel)),(incC true 22 44 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(incC true 11 22 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4588027) (.fork (leaf 1158785629363652716749034520660) (leaf 52212482138))) (.fork (.fork (leaf 56630687948871) (leaf 118208171548823)) (.fork (leaf 437334549187) (leaf 121509793800269)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 1228113899115946189564484649072) (leaf 4407711))) (.fork (.fork (leaf 4506031) (leaf 141303956250817)) (.fork (leaf 123709622509721) (leaf 76425118900227))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 44 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69826572574823) (.fork (leaf 16516663028424859803) (leaf 4260169))) (.fork (.fork (leaf 138004481728715) (leaf 4538777)) (.fork (leaf 124801482776611) (leaf 1188499817268455153417153937504)))) (.fork (.fork (leaf 132505178595533) (.fork (leaf 62127843385361) (leaf 100617059360903))) (.fork (.fork (leaf 58399683) (leaf 11545476112387)) (.fork (leaf 140204578824383) (leaf 747768376060085868192602570766))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132506789388457) (.fork (leaf 655) (leaf 112711552868493))) (.fork (.fork (leaf 53959077) (leaf 4211023)) (.fork (leaf 473577759523) (leaf 99517816021045)))) (.fork (.fork (leaf 101716972740661) (.fork (leaf 83022322917507) (leaf 1223161534422098876556561989742))) (.fork (.fork (leaf 88521223397517) (leaf 56908557)) (.fork (leaf 4424129) (leaf 48856629288))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 46734143692805) (.fork (leaf 55073325) (leaf 935920755438411884356153589818))) (.fork (.fork (leaf 4497955) (leaf 4424105)) (.fork (leaf 58384761) (leaf 4555177)))) (.fork (.fork (leaf 140204713140347) (.fork (leaf 4243835) (leaf 4555201))) (.fork (.fork (leaf 4506001) (leaf 101716973494325)) (.fork (leaf 138003407855771) (leaf 91818818592899))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 105015105871919) (.fork (leaf 4432411) (leaf 16079778123998781467))) (.fork (.fork (leaf 101716973658265) (leaf 665)) (.fork (leaf 141302345244833) (leaf 473846227747)))) (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4424149)) (.fork (leaf 66527500755017) (leaf 52883652708))) (.fork (.fork (leaf 455456154355) (leaf 635)) (.fork (leaf 123710025162959) (leaf 121509793341517))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(incC true 28 56 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (missingC h 49 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68727329169461) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295))) (.fork (.fork (leaf 106114751783085) (leaf 69826572574767)) (.fork (leaf 132507057627309) (leaf 56531679)))) (.fork (.fork (leaf 1104319288879598739917588643902) (.fork (leaf 4424161) (leaf 54532587))) (.fork (.fork (leaf 72019286728707) (leaf 138004481663099)) (.fork (leaf 940910596906454227163330347068) (leaf 56631493189671))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(monoC true 21 7 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(monoC true 10 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55401045) (.fork (leaf 4522421) (leaf 615))) (.fork (.fork (leaf 139103053652125) (leaf 114912724033613)) (.fork (leaf 4309361) (leaf 1064700371365736244199323451438)))) (.fork (.fork (leaf 141304358772929) (.fork (leaf 68726792233005) (leaf 16516627844052246619))) (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 139100905971885)) (.fork (leaf 124801482793059) (leaf 5014110))))) :=
  ⟨⟨⟨(monoC true 15 4 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 96217938911367) (.fork (leaf 54303183) (leaf 4407759))) (.fork (.fork (leaf 99517413531813) (leaf 58186665)) (.fork (leaf 141304358985975) (leaf 54494462076)))) (.fork (.fork (leaf 645) (.fork (leaf 4506061) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 138005018599603) (leaf 123705863938193)) (.fork (leaf 57645927) (leaf 68725718556749))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(monoC true 30 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (missingC h 61 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 569) (.fork (leaf 99509627953173) (leaf 4497955))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107)) (.fork (leaf 46732801122309) (leaf 129208120270947)))) (.fork (.fork (leaf 54876693) (.fork (leaf 4210987) (leaf 137997233119347))) (.fork (.fork (leaf 48934106603603) (leaf 1247920940039705215139034103928)) (.fork (leaf 58384717) (leaf 4489643))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 12 5 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578857083) (.fork (leaf 4440531) (leaf 124808194449539))) (.fork (.fork (leaf 134705812644067) (leaf 55253571)) (.fork (leaf 40669405231) (leaf 139103322218701)))) (.fork (.fork (leaf 911196408632676376074215096368) (.fork (leaf 4522397) (leaf 57088803))) (.fork (.fork (leaf 66526426865737) (leaf 67627146567723)) (.fork (leaf 1208304440598833875861399470184) (leaf 56171187))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(monoC true 24 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel)),(monoC true 19 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138001394393243) (.fork (leaf 45501833335) (leaf 87420906365063))) (.fork (.fork (leaf 443509318355) (leaf 58006419)) (.fork (leaf 4555181) (leaf 4440573)))) (.fork (.fork (leaf 4587989) (.fork (leaf 639) (leaf 140202833862815))) (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 4530727)) (.fork (leaf 123705863954577) (leaf 106114751766673))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel)),⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 8 16 4 (by decide +kernel)),(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16480616639220310139) (.fork (leaf 120407194820635) (leaf 45631544647683))) (.fork (.fork (leaf 4407743) (leaf 46843117578)) (.fork (leaf 4588001) (leaf 448073278175)))) (.fork (.fork (leaf 130304007577645) (.fork (leaf 4522491) (leaf 121510330736837))) (.fork (.fork (leaf 51944013910) (leaf 87421443301511)) (.fork (leaf 629) (leaf 67627683438675))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),(incC true 11 22 5 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 822024830477183337389646970892) (.fork (leaf 141304224555201) (leaf 16228362279233740827))) (.fork (.fork (leaf 138004616012003) (leaf 4473241)) (.fork (leaf 461765157637) (leaf 140200686117039)))) (.fork (.fork (.fork (leaf 124802288115811) (leaf 1188499817268446144018875940960)) (.fork (leaf 445254361817) (leaf 58383297))) (.fork (.fork (leaf 105015105904687) (leaf 140204578889919)) (.fork (leaf 85214231765019) (leaf 136905372803301))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 6 (by decide +kernel)),(monoC true 31 10 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55958169) (.fork (leaf 653) (leaf 111610833232003))) (.fork (.fork (leaf 53942691) (leaf 134705544077493)) (.fork (leaf 99513654485013) (leaf 4596271)))) (.fork (.fork (leaf 4571547) (.fork (leaf 56892171) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 42336097181701) (leaf 129207851311203)) (.fork (leaf 55056939) (leaf 137996964552795))))) :=
  ⟨⟨⟨(monoC true 18 5 (by decide)),⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel)),⟨(monoC true 23 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4456953) (.fork (leaf 1049843277800734667185996464168) (leaf 1054795642494563965795006758954))) (.fork (.fork (leaf 841863303177095435342177665044) (leaf 139105067163771)) (.fork (leaf 95115071070253) (leaf 4596271)))) (.fork (.fork (leaf 4571537) (.fork (leaf 452368769771) (leaf 599))) (.fork (.fork (leaf 123709890928845) (leaf 91819355463811)) (.fork (leaf 911196409186092209084383756336) (leaf 4456943))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),⟨(incC true 14 28 4 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4210991) (.fork (leaf 1163737994057491022557568221270) (leaf 85218258313243))) (.fork (.fork (leaf 15935627749403353115) (leaf 56138415)) (.fork (leaf 136901614280857) (leaf 671)))) (.fork (.fork (leaf 473980461859) (.fork (leaf 4440493) (leaf 4473301))) (.fork (.fork (leaf 455590388467) (leaf 5218380)) (.fork (leaf 123710025162911) (leaf 53582199))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel)),(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 28 56 11 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 6 (by decide +kernel)),(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 4456945) (leaf 106113677910169))) (.fork (.fork (leaf 470758843163) (leaf 106114751766697)) (.fork (leaf 67626341195803) (leaf 69826438291503)))) (.fork (.fork (leaf 16476099295160590435) (.fork (leaf 139104127393965) (leaf 463241732871))) (.fork (.fork (leaf 125909315919971) (leaf 4522465)) (.fork (leaf 54680061) (leaf 4301323))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel)),(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 97318390243373) (.fork (leaf 4407803) (leaf 4268551))) (.fork (.fork (leaf 4211047) (leaf 56630151028807)) (.fork (leaf 4506085) (leaf 55433817)))) (.fork (.fork (leaf 435857973953) (.fork (leaf 121510062301261) (leaf 4391281))) (.fork (.fork (leaf 57269049) (leaf 141304224751809)) (.fork (leaf 4243739) (leaf 812149115899509319876720771140))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩⟩⟩,⟨⟨(incC true 3 7 2 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506089) (.fork (leaf 123709622067353) (leaf 56351433))) (.fork (.fork (leaf 5218911) (leaf 54335955)) (.fork (leaf 4506063) (leaf 96218610196615)))) (.fork (.fork (leaf 476799378221) (.fork (leaf 70927023808625) (leaf 55827081))) (.fork (.fork (leaf 43488321625) (leaf 4325689)) (.fork (leaf 85221614641283) (leaf 136905641074869))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 30 61 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩⟩,⟨⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123705863905425) (.fork (leaf 472369652513) (leaf 68725718491165))) (.fork (.fork (leaf 38655893521) (leaf 114912858317003)) (.fork (leaf 132507191861423) (leaf 4489627)))) (.fork (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 48185458718) (leaf 54431396159491))) (.fork (.fork (leaf 55024167) (leaf 1247920940039705221737177612408)) (.fork (leaf 58384727) (leaf 4571563))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel)),⟨(incC true 27 55 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel)),⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(endC h 42 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578398331) (.fork (leaf 742796666782183246296282071052) (leaf 117110136316053))) (.fork (.fork (leaf 452771472107) (leaf 53002939)) (.fork (leaf 121510062301381) (leaf 4227441)))) (.fork (.fork (.fork (leaf 467805692693) (leaf 141304358969537)) (.fork (leaf 26941189365777) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 62129722466349) (leaf 15935667331822084195)) (.fork (leaf 1010224360840251973481186525208) (leaf 460288582399))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 14 28 7 (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 24 49 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138001260044443) (.fork (leaf 681) (leaf 96217938927759))) (.fork (.fork (leaf 4210983) (leaf 475322802985)) (.fork (leaf 4522493) (leaf 4235779)))) (.fork (.fork (leaf 55777923) (.fork (leaf 43085619283) (leaf 53746059))) (.fork (.fork (leaf 54428711542787) (leaf 4424141)) (.fork (leaf 138005152948451) (leaf 106113677893785))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 17 5 (by decide)),⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 40133315338245) (.fork (leaf 16223910910703919227) (leaf 56711925))) (.fork (.fork (leaf 47245819920) (leaf 133606032564323)) (.fork (leaf 132505178579089) (leaf 137997098901611)))) (.fork (.fork (leaf 141303956185305) (.fork (leaf 103915459813421) (leaf 1158778375661147563935220793428))) (.fork (.fork (leaf 70927023825007) (leaf 4440517)) (.fork (leaf 66528037642343) (leaf 128108608643239))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 100615582834823) (.fork (leaf 66528306044981) (leaf 4243789))) (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 141303956119745)) (.fork (leaf 62129856897103) (leaf 16512158879041675419)))) (.fork (.fork (leaf 4276553) (.fork (leaf 138004481728683) (leaf 4571545))) (.fork (.fork (leaf 56498907) (leaf 124802288148579)) (.fork (leaf 133) (leaf 1188499817268455153417690808416))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54483429) (.fork (leaf 114912858316945) (leaf 478410187567))) (.fork (.fork (leaf 37933755179011) (leaf 131403384971311)) (.fork (leaf 70926889590897) (leaf 55990941)))) (.fork (.fork (leaf 106115288703145) (.fork (leaf 44025258081) (leaf 112711552966797))) (.fork (.fork (leaf 442032743119) (leaf 57826173)) (.fork (leaf 91818415939715) (leaf 4456897))))) :=
  ⟨⟨⟨(monoC true 10 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel)),⟨(carry (bothC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 7 14 4 (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4243813) (.fork (leaf 55530236715013) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4424081) (leaf 451160662759)) (.fork (leaf 139105066262651) (leaf 4522489)))) (.fork (.fork (leaf 4456873) (.fork (leaf 58384765) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 64328208916533) (leaf 1228113899115955198964373520496)) (.fork (leaf 470624609051) (leaf 97318524526737))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),⟨(endC h 61 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 26 52 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136904298930389) (.fork (leaf 62129856700463) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 139104127590573) (leaf 102814874558491)) (.fork (leaf 463107498759) (leaf 4456929)))) (.fork (.fork (leaf 132506252353743) (.fork (leaf 72020360470531) (leaf 138004481400955))) (.fork (.fork (leaf 4243757) (leaf 1119166712108022117865006071876)) (.fork (leaf 886434585716887172541300916262) (leaf 4440549))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 21 42 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55417431) (.fork (leaf 4555189) (leaf 41743278143))) (.fork (.fork (leaf 84122371432583) (leaf 53188935)) (.fork (leaf 4334095) (leaf 57252663)))) (.fork (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 141304224751857) (leaf 120406925860891))) (.fork (.fork (leaf 16512123694669062235) (leaf 4456937)) (.fork (leaf 1010224359954776731096469012504) (leaf 56335047))))) :=
  ⟨⟨⟨(monoC true 15 5 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124801751228515) (.fork (leaf 5014111) (leaf 54319569))) (.fork (.fork (leaf 62127843418185) (leaf 1242968575345848894931856703606)) (.fork (leaf 125906229502117) (leaf 476665144109)))) (.fork (.fork (.fork (leaf 54628696190) (leaf 55810695)) (.fork (leaf 4473271) (leaf 43354087511))) (.fork (.fork (leaf 440556167885) (leaf 29140078338053)) (.fork (leaf 139104933028021) (leaf 123708011454621))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 6 13 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 472235418401) (.fork (leaf 51132995575837) (leaf 99513654517813))) (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 140203907735759)) (.fork (leaf 4407707) (leaf 133606166782051)))) (.fork (.fork (leaf 54893079) (.fork (leaf 132506252353681) (leaf 137997233119339))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 4506027)) (.fork (leaf 4243797) (leaf 140204578791547))))) :=
  ⟨⟨⟨(incC true 27 55 9 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 12 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124808731320451) (.fork (leaf 128108474425541) (leaf 452637237995))) (.fork (.fork (leaf 134702322327605) (leaf 4972590)) (.fork (leaf 123709890863261) (leaf 911196409186092210184164016176)))) (.fork (.fork (leaf 112706183602245) (.fork (leaf 4538781) (leaf 467671458581))) (.fork (.fork (leaf 131404458745903) (leaf 141304358969585)) (.fork (leaf 136905775325399) (leaf 62129722662957))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 48933703852041) (.fork (leaf 1208304440340565946931072008296) (leaf 460154348287))) (.fork (.fork (leaf 138001528610971) (leaf 679)) (.fork (leaf 96216999387271) (leaf 727958915513773156287776047110)))) (.fork (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 62127843434569) (leaf 4571565))) (.fork (.fork (leaf 846815668756404478836625522758) (leaf 4465183)) (.fork (leaf 53689057392) (leaf 455858856691))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 27, 3, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 42951385169) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 4555249) (leaf 123708011454623)) (.fork (leaf 132504104607917) (leaf 16476112489837125755)))) (.fork (.fork (leaf 56695539) (.fork (leaf 4456895) (leaf 127008962797667))) (.fork (.fork (leaf 54712833) (leaf 132506252353741)) (.fork (leaf 137997233135739) (leaf 95118829920301))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 22 6 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 100615985504407) (leaf 92919001391241))) (.fork (.fork (leaf 1025081454921766890906921844766) (leaf 141303956250849)) (.fork (leaf 16223858129850556443) (leaf 138004750229731)))) (.fork (.fork (leaf 4522393) (.fork (leaf 140200686117023) (leaf 124801482776643))) (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 123709085573325)) (.fork (leaf 4456951) (leaf 127004935774343))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 478275953455) (.fork (leaf 140204578824415) (leaf 55974555))) (.fork (.fork (leaf 101717107974297) (leaf 43891023967)) (.fork (leaf 95118293082253) (leaf 441898509007)))) (.fork (.fork (leaf 57809787) (.fork (leaf 78624276406403) (leaf 4506059))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708)) (.fork (leaf 55531042054213) (leaf 133605898084451))))) :=
  ⟨⟨⟨(incC true 31 62 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 28 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 990405230067978467210733617168) (.fork (leaf 451026428647) (leaf 4473337))) (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 58384753)) (.fork (leaf 4407723) (leaf 841863304062557166928214507588)))) (.fork (.fork (leaf 139105067032699) (.fork (leaf 124807791796355) (leaf 50064736314))) (.fork (.fork (leaf 4588003) (leaf 55237185)) (.fork (leaf 139103322218709) (leaf 911196409186092210183895384112))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel)),⟨(incC true 13 26 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440477) (.fork (leaf 57072417) (leaf 131403384938543))) (.fork (.fork (leaf 56154801) (leaf 45099130993)) (.fork (leaf 123710025179345) (leaf 443375084243)))) (.fork (.fork (.fork (leaf 62127843434573) (leaf 140204444672215)) (.fork (leaf 57990033) (leaf 4489645))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4522453)) (.fork (leaf 66528037642341) (leaf 53286355050))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel)),⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 6 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55630449) (.fork (leaf 66524279136309) (leaf 140202833862863))) (.fork (.fork (leaf 4489713) (leaf 123705863954585)) (.fork (leaf 97318390276241) (leaf 67626072694811)))) (.fork (.fork (leaf 127008827564131) (.fork (leaf 4538849) (leaf 447939044063))) (.fork (.fork (leaf 4325753) (leaf 103915728511021)) (.fork (leaf 4440571) (leaf 42334217674757))))) :=
  ⟨⟨⟨(monoC true 16 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 92919001325703) (.fork (leaf 130306155323469) (leaf 67627817787491))) (.fork (.fork (leaf 851768033450251791294591041560) (leaf 141304224686305)) (.fork (leaf 461630923525) (leaf 673482905652448238364382052364)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 445120127705) (leaf 127005338443943))) (.fork (.fork (leaf 58219437) (leaf 136904835915945)) (.fork (leaf 649) (leaf 85221748859011))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel)),⟨(incC true 9 19 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139104664461493) (.fork (leaf 123708011454617) (leaf 577))) (.fork (.fork (leaf 4563499) (leaf 4522395)) (.fork (leaf 56875785) (leaf 1109271653573455062323789299776)))) (.fork (.fork (leaf 46734412161093) (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888))) (.fork (.fork (leaf 55040553) (leaf 137996964618331)) (.fork (leaf 1247920940039705221737177874552) (leaf 138005018534011))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 97318389293101) (.fork (leaf 134705544192197) (leaf 117110136348821))) (.fork (.fork (leaf 4440501) (leaf 121510330736797)) (.fork (leaf 4260209) (leaf 141304358904033)))) (.fork (.fork (leaf 62125695688749) (.fork (leaf 86322064891931) (leaf 1208304440598833875863278780520))) (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 106115557138605)) (.fork (leaf 46173003905) (leaf 141302345474265))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124806046703747) (.fork (leaf 58039191) (leaf 4268551))) (.fork (.fork (leaf 66528037642313) (leaf 643)) (.fork (leaf 53762445) (leaf 4440525)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 123705863938201) (leaf 57629541))) (.fork (.fork (leaf 4465183) (leaf 18144022454287)) (.fork (leaf 464584073995) (leaf 29139004465157))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)),⟨(monoC true 29 11 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 6 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 47380054034) (.fork (leaf 125909316690019) (leaf 54843921))) (.fork (.fork (leaf 737863646672391243276268879882) (leaf 137997098901595)) (.fork (leaf 836910939368709853920291733522) (leaf 1158785629363652716749034913876)))) (.fork (.fork (leaf 62129454243913) (.fork (leaf 118207768879239) (leaf 437468783299))) (.fork (.fork (leaf 112713163448397) (leaf 66528305913909)) (.fork (leaf 1228113899115955198962762645616) (leaf 57432909))))) :=
  ⟨⟨⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4276569) (.fork (leaf 141303419248833) (leaf 99517815234611))) (.fork (.fork (leaf 89619258433539) (leaf 62129856897071)) (.fork (leaf 132507057823917) (leaf 87421711769627)))) (.fork (.fork (leaf 56515293) (.fork (leaf 1105924) (leaf 1188490447982663666200514658400))) (.fork (.fork (leaf 54499815) (leaf 7129)) (.fork (leaf 85218258296859) (leaf 48933166964745))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 21 6 (by decide)),⟨(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 4 (by decide)),(limitC h true)⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 4] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136904835899561) (.fork (leaf 106115288703129) (leaf 657))) (.fork (.fork (leaf 473711993635) (leaf 138003542139035)) (.fork (leaf 109410601984131) (leaf 56924943)))) (.fork (.fork (.fork (leaf 4489665) (leaf 49259331630)) (.fork (leaf 4407779) (leaf 4456849))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4555257) (leaf 4473257))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(incC true 28 56 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4588025))) (.fork (.fork (leaf 4211067) (leaf 4522433)) (.fork (leaf 46734412128261) (leaf 4440547)))) (.fork (.fork (leaf 4489617) (.fork (leaf 101716973625397) (leaf 138003676356763))) (.fork (.fork (leaf 83022725570691) (leaf 66526426882121)) (.fork (leaf 16084282273381965851) (leaf 56007327))))) (.fork (.fork (.fork (leaf 136902151184565) (.fork (leaf 44562194537) (leaf 68723570810925))) (.fork (.fork (leaf 123710025212121) (leaf 56628540203047)) (.fork (leaf 57842559) (leaf 130303738880045)))) (.fork (.fork (leaf 141304224768221) (.fork (leaf 4506053) (leaf 118209782161559))) (.fork (.fork (leaf 42548682827) (leaf 68727329300533)) (.fork (leaf 1228109365533442170262822191216) (leaf 470490374939)))))) (.fork (.fork (.fork (.fork (leaf 97318524526761) (.fork (leaf 136903762043033) (leaf 107211444477955))) (.fork (.fork (leaf 139104396091565) (leaf 1188499817268455153417691201632)) (.fork (leaf 54516201) (leaf 931005867666333557036501762136)))) (.fork (.fork (leaf 72018749857795) (.fork (leaf 138005018271867) (leaf 130303738617901))) (.fork (.fork (leaf 125908377247941) (leaf 1198399711211152762293703704676)) (.fork (leaf 4473269) (leaf 41206341687))))) (.fork (.fork (.fork (leaf 114912724033677) (.fork (leaf 4292977) (leaf 105014166282395))) (.fork (.fork (leaf 57236277) (leaf 141304358904001)) (.fork (leaf 87421576536091) (leaf 59930162339885)))) (.fork (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 56318661) (leaf 103915996946589))) (.fork (.fork (leaf 689) (leaf 123709890961569)) (.fork (leaf 113811198713999) (leaf 124806583574659))))))) (.fork (.fork (.fork (.fork (.fork (leaf 475457037097) (.fork (leaf 4588029) (leaf 54225993848))) (.fork (.fork (leaf 55794309) (leaf 43433863667727)) (.fork (leaf 43219853397) (leaf 772530199529286403885239697432)))) (.fork (.fork (leaf 440421933773) (.fork (leaf 66528440279127) (leaf 138005018599635))) (.fork (.fork (leaf 106113677893777) (leaf 472101184289)) (.fork (leaf 1074605100974805312646807699506) (leaf 38118957065))))) (.fork (.fork (.fork (leaf 34636831121435) (.fork (leaf 120409073868827) (leaf 56728311))) (.fork (.fork (leaf 4399639) (leaf 125909316427875)) (.fork (leaf 54860307) (leaf 95119231787051)))) (.fork (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 58384713) (leaf 4440491))) (.fork (.fork (leaf 139105066770555) (leaf 130307766132963)) (.fork (leaf 452503003883) (leaf 99516876496949)))))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (.fork (leaf 911196409186092210184163819568) (leaf 4489629))) (.fork (.fork (leaf 467537224469) (leaf 67627146567755)) (.fork (leaf 673) (leaf 1143928535577249675705230409806)))) (.fork (.fork (leaf 4506029) (.fork (leaf 4424189) (leaf 4538837))) (.fork (.fork (leaf 62129454227529) (leaf 455724622579)) (.fork (leaf 25840603766799) (leaf 42817151055))))) (.fork (.fork (.fork (leaf 123710025097375) (.fork (leaf 1138971334737397541162416439372) (leaf 4506097))) (.fork (.fork (leaf 106113677910161) (leaf 470893077275)) (.fork (leaf 132503030833321) (leaf 67626072629275)))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 107213323526147)) (.fork (leaf 4243787) (leaf 102815008776219))) (.fork (.fork (leaf 141304358510783) (leaf 4563499)) (.fork (leaf 54696447) (leaf 97318390046765)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489723) (.fork (leaf 51809779796) (leaf 56630687899719))) (.fork (.fork (leaf 4588005) (leaf 55450203)) (.fork (leaf 42145980485) (leaf 114912723574861)))) (.fork (.fork (leaf 57285435) (.fork (leaf 4407727) (leaf 141304224686273))) (.fork (.fork (leaf 62125695672337) (leaf 4588009)) (.fork (leaf 4456857) (leaf 56367819))))) (.fork (.fork (.fork (leaf 106115691307167) (.fork (leaf 124801751244899) (leaf 62127843418129))) (.fork (.fork (leaf 100616656707719) (leaf 476933612333)) (.fork (leaf 140204578889951) (leaf 106115288719541)))) (.fork (.fork (leaf 43756789853) (.fork (leaf 94018647187587) (leaf 53926305))) (.fork (.fork (leaf 65427854778423) (leaf 139104664330421)) (.fork (leaf 123708011454609) (leaf 4440523)))))) (.fork (.fork (.fork (.fork (leaf 4538779) (.fork (leaf 1109271653573455062324326170688) (leaf 48453926946))) (.fork (.fork (leaf 55530505183301) (leaf 129207851573347)) (.fork (leaf 990414902064831194602836918288) (leaf 450892194535)))) (.fork (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 58384741) (leaf 4571561))) (.fork (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234)) (.fork (leaf 4571585) (leaf 49796268086))))) (.fork (.fork (.fork (leaf 4506083) (.fork (leaf 4538769) (leaf 55220799))) (.fork (.fork (leaf 134702591025205) (leaf 40132468775)) (.fork (leaf 138003407790235) (leaf 112706183635021)))) (.fork (.fork (leaf 4407791) (.fork (leaf 1020129090227928585098253926428) (leaf 57056031))) (.fork (.fork (leaf 15940131898786537499) (leaf 136905372803241)) (.fork (leaf 136901614280873) (leaf 44964896879))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44535523156041) (.fork (leaf 4440533) (leaf 55614063))) (.fork (.fork (leaf 42682916941) (leaf 140202833862871)) (.fork (leaf 53565813) (leaf 1138976170883397857448144502860)))) (.fork (.fork (leaf 88521357598865) (.fork (leaf 57465681) (leaf 132503030849709))) (.fork (.fork (leaf 67626206978075) (leaf 123709622493337)) (.fork (leaf 16480603444543774819) (leaf 130307497500845))))) (.fork (.fork (.fork (leaf 120407060602907) (.fork (leaf 56548065) (leaf 4374801))) (.fork (.fork (leaf 4489697) (leaf 54663675)) (.fork (leaf 4276601) (leaf 72022507954179)))) (.fork (.fork (leaf 130303739125805) (.fork (leaf 1252872095844639916863203786938) (leaf 4243837))) (.fork (.fork (leaf 51407077454) (leaf 4473317)) (.fork (leaf 623) (leaf 92918464454791)))))) (.fork (.fork (.fork (.fork (leaf 121510062301325) (.fork (leaf 141304224751841) (leaf 123709622509781))) (.fork (.fork (leaf 4473321) (leaf 1010214688548219814063071363096)) (.fork (leaf 106115691372719) (leaf 42686259806)))) (.fork (.fork (leaf 113811198697607) (.fork (leaf 444985893593) (leaf 44535388905489))) (.fork (.fork (leaf 58203051) (leaf 647)) (.fork (leaf 55528894341157) (leaf 4587981))))) (.fork (.fork (.fork (leaf 136905641205941) (.fork (leaf 106113677861009) (leaf 57662313))) (.fork (.fork (leaf 4473267) (leaf 140203907735727)) (.fork (leaf 4440475) (leaf 464852542219)))) (.fork (.fork (.fork (leaf 48051224604) (leaf 54430859288579)) (.fork (leaf 990414902064898750246514917392) (leaf 137997233119323))) (.fork (.fork (leaf 4243795) (leaf 1247920940039705221736103870584)) (.fork (leaf 1049843277800734667185862017064) (leaf 58384725))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578660475) (.fork (leaf 70926889607261) (leaf 61029808365639))) (.fork (.fork (leaf 50601672770) (leaf 134706081079523)) (.fork (leaf 99516339658901) (leaf 1079557465668652625655670014100)))) (.fork (.fork (leaf 4972718) (.fork (leaf 139103322218653) (leaf 911196409186092210184164016208))) (.fork (.fork (leaf 4571549) (leaf 57105189)) (.fork (leaf 141304358969569) (leaf 4407767))))) (.fork (.fork (.fork (leaf 68727060930605) (.fork (leaf 15940171481205268579) (leaf 56187573))) (.fork (.fork (leaf 138001260109979) (leaf 45636067449)) (.fork (leaf 113809185431687) (leaf 443643552467)))) (.fork (.fork (leaf 136905775308983) (.fork (leaf 58022805) (leaf 4235779))) (.fork (.fork (leaf 4489725) (leaf 53823291506)) (.fork (leaf 641) (leaf 54428443107331)))))) (.fork (.fork (.fork (.fork (leaf 123709890896077) (.fork (leaf 69827109511271) (leaf 4588017))) (.fork (.fork (leaf 88521223381137) (leaf 57613155)) (.fork (leaf 132503030833297) (leaf 136904298930329)))) (.fork (.fork (leaf 4432411) (.fork (leaf 16228415060087103611) (leaf 464449839883))) (.fork (.fork (leaf 129207986053219) (leaf 448207512287)) (.fork (leaf 123709085556881) (leaf 137997098901619))))) (.fork (.fork (.fork (leaf 4588027) (.fork (leaf 1158785629363652716749034520660) (leaf 52212482138))) (.fork (.fork (leaf 56630687948871) (leaf 118208171548823)) (.fork (leaf 437334549187) (leaf 121509793800269)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 1228113899115946189564484649072) (leaf 4407711))) (.fork (.fork (leaf 4506031) (leaf 141303956250817)) (.fork (leaf 123709622509721) (leaf 76425118900227))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574823) (.fork (leaf 16516663028424859803) (leaf 4260169))) (.fork (.fork (leaf 138004481728715) (leaf 4538777)) (.fork (leaf 124801482776611) (leaf 1188499817268455153417153937504)))) (.fork (.fork (leaf 132505178595533) (.fork (leaf 62127843385361) (leaf 100617059360903))) (.fork (.fork (leaf 58399683) (leaf 11545476112387)) (.fork (leaf 140204578824383) (leaf 747768376060085868192602570766))))) (.fork (.fork (.fork (leaf 132506789388457) (.fork (leaf 655) (leaf 112711552868493))) (.fork (.fork (leaf 53959077) (leaf 4211023)) (.fork (leaf 473577759523) (leaf 99517816021045)))) (.fork (.fork (leaf 101716972740661) (.fork (leaf 83022322917507) (leaf 1223161534422098876556561989742))) (.fork (.fork (leaf 88521223397517) (leaf 56908557)) (.fork (leaf 4424129) (leaf 48856629288)))))) (.fork (.fork (.fork (.fork (leaf 46734143692805) (.fork (leaf 55073325) (leaf 935920755438411884356153589818))) (.fork (.fork (leaf 4497955) (leaf 4424105)) (.fork (leaf 58384761) (leaf 4555177)))) (.fork (.fork (leaf 140204713140347) (.fork (leaf 4243835) (leaf 4555201))) (.fork (.fork (leaf 4506001) (leaf 101716973494325)) (.fork (leaf 138003407855771) (leaf 91818818592899))))) (.fork (.fork (.fork (leaf 105015105871919) (.fork (leaf 4432411) (leaf 16079778123998781467))) (.fork (.fork (leaf 101716973658265) (leaf 665)) (.fork (leaf 141302345244833) (leaf 473846227747)))) (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4424149)) (.fork (leaf 66527500755017) (leaf 52883652708))) (.fork (.fork (leaf 455456154355) (leaf 635)) (.fork (leaf 123710025162959) (leaf 121509793341517)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329169461) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295))) (.fork (.fork (leaf 106114751783085) (leaf 69826572574767)) (.fork (leaf 132507057627309) (leaf 56531679)))) (.fork (.fork (leaf 1104319288879598739917588643902) (.fork (leaf 4424161) (leaf 54532587))) (.fork (.fork (leaf 72019286728707) (leaf 138004481663099)) (.fork (leaf 940910596906454227163330347068) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 55401045) (.fork (leaf 4522421) (leaf 615))) (.fork (.fork (leaf 139103053652125) (leaf 114912724033613)) (.fork (leaf 4309361) (leaf 1064700371365736244199323451438)))) (.fork (.fork (leaf 141304358772929) (.fork (leaf 68726792233005) (leaf 16516627844052246619))) (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 139100905971885)) (.fork (leaf 124801482793059) (leaf 5014110)))))) (.fork (.fork (.fork (.fork (leaf 96217938911367) (.fork (leaf 54303183) (leaf 4407759))) (.fork (.fork (leaf 99517413531813) (leaf 58186665)) (.fork (leaf 141304358985975) (leaf 54494462076)))) (.fork (.fork (leaf 645) (.fork (leaf 4506061) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 138005018599603) (leaf 123705863938193)) (.fork (leaf 57645927) (leaf 68725718556749))))) (.fork (.fork (.fork (leaf 569) (.fork (leaf 99509627953173) (leaf 4497955))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107)) (.fork (leaf 46732801122309) (leaf 129208120270947)))) (.fork (.fork (leaf 54876693) (.fork (leaf 4210987) (leaf 137997233119347))) (.fork (.fork (leaf 48934106603603) (leaf 1247920940039705215139034103928)) (.fork (leaf 58384717) (leaf 4489643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204578857083) (.fork (leaf 4440531) (leaf 124808194449539))) (.fork (.fork (leaf 134705812644067) (leaf 55253571)) (.fork (leaf 40669405231) (leaf 139103322218701)))) (.fork (.fork (leaf 911196408632676376074215096368) (.fork (leaf 4522397) (leaf 57088803))) (.fork (.fork (leaf 66526426865737) (leaf 67627146567723)) (.fork (leaf 1208304440598833875861399470184) (leaf 56171187))))) (.fork (.fork (.fork (leaf 138001394393243) (.fork (leaf 45501833335) (leaf 87420906365063))) (.fork (.fork (leaf 443509318355) (leaf 58006419)) (.fork (leaf 4555181) (leaf 4440573)))) (.fork (.fork (leaf 4587989) (.fork (leaf 639) (leaf 140202833862815))) (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 4530727)) (.fork (leaf 123705863954577) (leaf 106114751766673)))))) (.fork (.fork (.fork (.fork (leaf 16480616639220310139) (.fork (leaf 120407194820635) (leaf 45631544647683))) (.fork (.fork (leaf 4407743) (leaf 46843117578)) (.fork (leaf 4588001) (leaf 448073278175)))) (.fork (.fork (leaf 130304007577645) (.fork (leaf 4522491) (leaf 121510330736837))) (.fork (.fork (leaf 51944013910) (leaf 87421443301511)) (.fork (leaf 629) (leaf 67627683438675))))) (.fork (.fork (.fork (leaf 822024830477183337389646970892) (.fork (leaf 141304224555201) (leaf 16228362279233740827))) (.fork (.fork (leaf 138004616012003) (leaf 4473241)) (.fork (leaf 461765157637) (leaf 140200686117039)))) (.fork (.fork (.fork (leaf 124802288115811) (leaf 1188499817268446144018875940960)) (.fork (leaf 445254361817) (leaf 58383297))) (.fork (.fork (leaf 105015105904687) (leaf 140204578889919)) (.fork (leaf 85214231765019) (leaf 136905372803301)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55958169) (.fork (leaf 653) (leaf 111610833232003))) (.fork (.fork (leaf 53942691) (leaf 134705544077493)) (.fork (leaf 99513654485013) (leaf 4596271)))) (.fork (.fork (leaf 4571547) (.fork (leaf 56892171) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 42336097181701) (leaf 129207851311203)) (.fork (leaf 55056939) (leaf 137996964552795))))) (.fork (.fork (.fork (leaf 4456953) (.fork (leaf 1049843277800734667185996464168) (leaf 1054795642494563965795006758954))) (.fork (.fork (leaf 841863303177095435342177665044) (leaf 139105067163771)) (.fork (leaf 95115071070253) (leaf 4596271)))) (.fork (.fork (leaf 4571537) (.fork (leaf 452368769771) (leaf 599))) (.fork (.fork (leaf 123709890928845) (leaf 91819355463811)) (.fork (leaf 911196409186092209084383756336) (leaf 4456943)))))) (.fork (.fork (.fork (.fork (leaf 4210991) (.fork (leaf 1163737994057491022557568221270) (leaf 85218258313243))) (.fork (.fork (leaf 15935627749403353115) (leaf 56138415)) (.fork (leaf 136901614280857) (leaf 671)))) (.fork (.fork (leaf 473980461859) (.fork (leaf 4440493) (leaf 4473301))) (.fork (.fork (leaf 455590388467) (leaf 5218380)) (.fork (leaf 123710025162911) (leaf 53582199))))) (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 4456945) (leaf 106113677910169))) (.fork (.fork (leaf 470758843163) (leaf 106114751766697)) (.fork (leaf 67626341195803) (leaf 69826438291503)))) (.fork (.fork (leaf 16476099295160590435) (.fork (leaf 139104127393965) (leaf 463241732871))) (.fork (.fork (leaf 125909315919971) (leaf 4522465)) (.fork (leaf 54680061) (leaf 4301323))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318390243373) (.fork (leaf 4407803) (leaf 4268551))) (.fork (.fork (leaf 4211047) (leaf 56630151028807)) (.fork (leaf 4506085) (leaf 55433817)))) (.fork (.fork (leaf 435857973953) (.fork (leaf 121510062301261) (leaf 4391281))) (.fork (.fork (leaf 57269049) (leaf 141304224751809)) (.fork (leaf 4243739) (leaf 812149115899509319876720771140))))) (.fork (.fork (.fork (leaf 4506089) (.fork (leaf 123709622067353) (leaf 56351433))) (.fork (.fork (leaf 5218911) (leaf 54335955)) (.fork (leaf 4506063) (leaf 96218610196615)))) (.fork (.fork (leaf 476799378221) (.fork (leaf 70927023808625) (leaf 55827081))) (.fork (.fork (leaf 43488321625) (leaf 4325689)) (.fork (leaf 85221614641283) (leaf 136905641074869)))))) (.fork (.fork (.fork (.fork (leaf 123705863905425) (.fork (leaf 472369652513) (leaf 68725718491165))) (.fork (.fork (leaf 38655893521) (leaf 114912858317003)) (.fork (leaf 132507191861423) (leaf 4489627)))) (.fork (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 48185458718) (leaf 54431396159491))) (.fork (.fork (leaf 55024167) (leaf 1247920940039705221737177612408)) (.fork (leaf 58384727) (leaf 4571563))))) (.fork (.fork (.fork (leaf 140204578398331) (.fork (leaf 742796666782183246296282071052) (leaf 117110136316053))) (.fork (.fork (leaf 452771472107) (leaf 53002939)) (.fork (leaf 121510062301381) (leaf 4227441)))) (.fork (.fork (.fork (leaf 467805692693) (leaf 141304358969537)) (.fork (leaf 26941189365777) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 62129722466349) (leaf 15935667331822084195)) (.fork (leaf 1010224360840251973481186525208) (leaf 460288582399)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138001260044443) (.fork (leaf 681) (leaf 96217938927759))) (.fork (.fork (leaf 4210983) (leaf 475322802985)) (.fork (leaf 4522493) (leaf 4235779)))) (.fork (.fork (leaf 55777923) (.fork (leaf 43085619283) (leaf 53746059))) (.fork (.fork (leaf 54428711542787) (leaf 4424141)) (.fork (leaf 138005152948451) (leaf 106113677893785))))) (.fork (.fork (.fork (leaf 40133315338245) (.fork (leaf 16223910910703919227) (leaf 56711925))) (.fork (.fork (leaf 47245819920) (leaf 133606032564323)) (.fork (leaf 132505178579089) (leaf 137997098901611)))) (.fork (.fork (leaf 141303956185305) (.fork (leaf 103915459813421) (leaf 1158778375661147563935220793428))) (.fork (.fork (leaf 70927023825007) (leaf 4440517)) (.fork (leaf 66528037642343) (leaf 128108608643239)))))) (.fork (.fork (.fork (.fork (leaf 100615582834823) (.fork (leaf 66528306044981) (leaf 4243789))) (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 141303956119745)) (.fork (leaf 62129856897103) (leaf 16512158879041675419)))) (.fork (.fork (leaf 4276553) (.fork (leaf 138004481728683) (leaf 4571545))) (.fork (.fork (leaf 56498907) (leaf 124802288148579)) (.fork (leaf 133) (leaf 1188499817268455153417690808416))))) (.fork (.fork (.fork (leaf 54483429) (.fork (leaf 114912858316945) (leaf 478410187567))) (.fork (.fork (leaf 37933755179011) (leaf 131403384971311)) (.fork (leaf 70926889590897) (leaf 55990941)))) (.fork (.fork (leaf 106115288703145) (.fork (leaf 44025258081) (leaf 112711552966797))) (.fork (.fork (leaf 442032743119) (leaf 57826173)) (.fork (leaf 91818415939715) (leaf 4456897))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243813) (.fork (leaf 55530236715013) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4424081) (leaf 451160662759)) (.fork (leaf 139105066262651) (leaf 4522489)))) (.fork (.fork (leaf 4456873) (.fork (leaf 58384765) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 64328208916533) (leaf 1228113899115955198964373520496)) (.fork (leaf 470624609051) (leaf 97318524526737))))) (.fork (.fork (.fork (leaf 136904298930389) (.fork (leaf 62129856700463) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 139104127590573) (leaf 102814874558491)) (.fork (leaf 463107498759) (leaf 4456929)))) (.fork (.fork (leaf 132506252353743) (.fork (leaf 72020360470531) (leaf 138004481400955))) (.fork (.fork (leaf 4243757) (leaf 1119166712108022117865006071876)) (.fork (leaf 886434585716887172541300916262) (leaf 4440549)))))) (.fork (.fork (.fork (.fork (leaf 55417431) (.fork (leaf 4555189) (leaf 41743278143))) (.fork (.fork (leaf 84122371432583) (leaf 53188935)) (.fork (leaf 4334095) (leaf 57252663)))) (.fork (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 141304224751857) (leaf 120406925860891))) (.fork (.fork (leaf 16512123694669062235) (leaf 4456937)) (.fork (leaf 1010224359954776731096469012504) (leaf 56335047))))) (.fork (.fork (.fork (leaf 124801751228515) (.fork (leaf 5014111) (leaf 54319569))) (.fork (.fork (leaf 62127843418185) (leaf 1242968575345848894931856703606)) (.fork (leaf 125906229502117) (leaf 476665144109)))) (.fork (.fork (.fork (leaf 54628696190) (leaf 55810695)) (.fork (leaf 4473271) (leaf 43354087511))) (.fork (.fork (leaf 440556167885) (leaf 29140078338053)) (.fork (leaf 139104933028021) (leaf 123708011454621))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 472235418401) (.fork (leaf 51132995575837) (leaf 99513654517813))) (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 140203907735759)) (.fork (leaf 4407707) (leaf 133606166782051)))) (.fork (.fork (leaf 54893079) (.fork (leaf 132506252353681) (leaf 137997233119339))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 4506027)) (.fork (leaf 4243797) (leaf 140204578791547))))) (.fork (.fork (.fork (leaf 124808731320451) (.fork (leaf 128108474425541) (leaf 452637237995))) (.fork (.fork (leaf 134702322327605) (leaf 4972590)) (.fork (leaf 123709890863261) (leaf 911196409186092210184164016176)))) (.fork (.fork (leaf 112706183602245) (.fork (leaf 4538781) (leaf 467671458581))) (.fork (.fork (leaf 131404458745903) (leaf 141304358969585)) (.fork (leaf 136905775325399) (leaf 62129722662957)))))) (.fork (.fork (.fork (.fork (leaf 48933703852041) (.fork (leaf 1208304440340565946931072008296) (leaf 460154348287))) (.fork (.fork (leaf 138001528610971) (leaf 679)) (.fork (leaf 96216999387271) (leaf 727958915513773156287776047110)))) (.fork (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 62127843434569) (leaf 4571565))) (.fork (.fork (leaf 846815668756404478836625522758) (leaf 4465183)) (.fork (leaf 53689057392) (leaf 455858856691))))) (.fork (.fork (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 42951385169) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 4555249) (leaf 123708011454623)) (.fork (leaf 132504104607917) (leaf 16476112489837125755)))) (.fork (.fork (leaf 56695539) (.fork (leaf 4456895) (leaf 127008962797667))) (.fork (.fork (leaf 54712833) (leaf 132506252353741)) (.fork (leaf 137997233135739) (leaf 95118829920301))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 100615985504407) (leaf 92919001391241))) (.fork (.fork (leaf 1025081454921766890906921844766) (leaf 141303956250849)) (.fork (leaf 16223858129850556443) (leaf 138004750229731)))) (.fork (.fork (leaf 4522393) (.fork (leaf 140200686117023) (leaf 124801482776643))) (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 123709085573325)) (.fork (leaf 4456951) (leaf 127004935774343))))) (.fork (.fork (.fork (leaf 478275953455) (.fork (leaf 140204578824415) (leaf 55974555))) (.fork (.fork (leaf 101717107974297) (leaf 43891023967)) (.fork (leaf 95118293082253) (leaf 441898509007)))) (.fork (.fork (leaf 57809787) (.fork (leaf 78624276406403) (leaf 4506059))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708)) (.fork (leaf 55531042054213) (leaf 133605898084451)))))) (.fork (.fork (.fork (.fork (leaf 990405230067978467210733617168) (.fork (leaf 451026428647) (leaf 4473337))) (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 58384753)) (.fork (leaf 4407723) (leaf 841863304062557166928214507588)))) (.fork (.fork (leaf 139105067032699) (.fork (leaf 124807791796355) (leaf 50064736314))) (.fork (.fork (leaf 4588003) (leaf 55237185)) (.fork (leaf 139103322218709) (leaf 911196409186092210183895384112))))) (.fork (.fork (.fork (leaf 4440477) (.fork (leaf 57072417) (leaf 131403384938543))) (.fork (.fork (leaf 56154801) (leaf 45099130993)) (.fork (leaf 123710025179345) (leaf 443375084243)))) (.fork (.fork (.fork (leaf 62127843434573) (leaf 140204444672215)) (.fork (leaf 57990033) (leaf 4489645))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4522453)) (.fork (leaf 66528037642341) (leaf 53286355050)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55630449) (.fork (leaf 66524279136309) (leaf 140202833862863))) (.fork (.fork (leaf 4489713) (leaf 123705863954585)) (.fork (leaf 97318390276241) (leaf 67626072694811)))) (.fork (.fork (leaf 127008827564131) (.fork (leaf 4538849) (leaf 447939044063))) (.fork (.fork (leaf 4325753) (leaf 103915728511021)) (.fork (leaf 4440571) (leaf 42334217674757))))) (.fork (.fork (.fork (leaf 92919001325703) (.fork (leaf 130306155323469) (leaf 67627817787491))) (.fork (.fork (leaf 851768033450251791294591041560) (leaf 141304224686305)) (.fork (leaf 461630923525) (leaf 673482905652448238364382052364)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 445120127705) (leaf 127005338443943))) (.fork (.fork (leaf 58219437) (leaf 136904835915945)) (.fork (leaf 649) (leaf 85221748859011)))))) (.fork (.fork (.fork (.fork (leaf 139104664461493) (.fork (leaf 123708011454617) (leaf 577))) (.fork (.fork (leaf 4563499) (leaf 4522395)) (.fork (leaf 56875785) (leaf 1109271653573455062323789299776)))) (.fork (.fork (leaf 46734412161093) (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888))) (.fork (.fork (leaf 55040553) (leaf 137996964618331)) (.fork (leaf 1247920940039705221737177874552) (leaf 138005018534011))))) (.fork (.fork (.fork (leaf 97318389293101) (.fork (leaf 134705544192197) (leaf 117110136348821))) (.fork (.fork (leaf 4440501) (leaf 121510330736797)) (.fork (leaf 4260209) (leaf 141304358904033)))) (.fork (.fork (leaf 62125695688749) (.fork (leaf 86322064891931) (leaf 1208304440598833875863278780520))) (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 106115557138605)) (.fork (leaf 46173003905) (leaf 141302345474265))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124806046703747) (.fork (leaf 58039191) (leaf 4268551))) (.fork (.fork (leaf 66528037642313) (leaf 643)) (.fork (leaf 53762445) (leaf 4440525)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 123705863938201) (leaf 57629541))) (.fork (.fork (leaf 4465183) (leaf 18144022454287)) (.fork (leaf 464584073995) (leaf 29139004465157))))) (.fork (.fork (.fork (leaf 47380054034) (.fork (leaf 125909316690019) (leaf 54843921))) (.fork (.fork (leaf 737863646672391243276268879882) (leaf 137997098901595)) (.fork (leaf 836910939368709853920291733522) (leaf 1158785629363652716749034913876)))) (.fork (.fork (leaf 62129454243913) (.fork (leaf 118207768879239) (leaf 437468783299))) (.fork (.fork (leaf 112713163448397) (leaf 66528305913909)) (.fork (leaf 1228113899115955198962762645616) (leaf 57432909)))))) (.fork (.fork (.fork (.fork (leaf 4276569) (.fork (leaf 141303419248833) (leaf 99517815234611))) (.fork (.fork (leaf 89619258433539) (leaf 62129856897071)) (.fork (leaf 132507057823917) (leaf 87421711769627)))) (.fork (.fork (leaf 56515293) (.fork (leaf 1105924) (leaf 1188490447982663666200514658400))) (.fork (.fork (leaf 54499815) (leaf 7129)) (.fork (leaf 85218258296859) (leaf 48933166964745))))) (.fork (.fork (.fork (leaf 136904835899561) (.fork (leaf 106115288703129) (leaf 657))) (.fork (.fork (leaf 473711993635) (leaf 138003542139035)) (.fork (leaf 109410601984131) (leaf 56924943)))) (.fork (.fork (.fork (leaf 4489665) (leaf 49259331630)) (.fork (leaf 4407779) (leaf 4456849))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4555257) (leaf 4473257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [984185451792022408108281874,2432231888811823126,868114404279976009485094936,3961659608259595000986059673646,127596536630518583349,8451416384296620163979120697,8451416384296690532723298363,559878120757257931113495510918467675,147384471654,109803245671,8212023098997335974059544688,4476666848432088471460022194289,36775956594,38923702387,44830003316,49125494901,51273240694,52884050039,54494859384,55568732281,56105668730,56642605179,57179541628,57716478077,58253414526,59327287423,59864223872,60401160321,62548906114,64159715459,64696651908,66844397702,68992143495,170744811656,7933077041465602528099012745,7959673704645029549295374474,1901354979468,1907260625037,127989809984170758287,15624128417435802,15575371702440091,1038482444534174224814238,303476245283290184458277054,65443329058143235851358277046470,1761687081159,120541450441,120540664011,1439801270833192475938840372119165069064391943890276564,146312696021,150605435095,148996395226,145238757595,133428187357,146312433886,147384996063,32535322501045829548723421497921760,281811264703101614960239757234191732963,129132171494,133426352359,114098213098,88065688506734300762017215771376346345883749060850,534159391467474213483543551868506358,118260847290719539448,103009051139467647226105,121467608145554379007,281815159004974887521045105129060307201,244597424051107799771622916636940865795,252573684006177816238196290913606439172,8153984033592630577723019527,4482700129461215894136961126892461297929,265865153430275555696232120871325012239,148461097232,146850484497,150606221586,1840079802643,3644632100508856551023087980829,15324652449206561,1797660381476,1803565961509,15320253865824550,1031704150026294503215404,145237709104,1798198038834,1798735696184,311057201673539447808240220712296157498,150605697339,148997968188,126769088193474859326,1846523040063,1852427899201,121503641340619854146,1834710438211,15223485031092556,14682453367886158,1786386157903,145239019856,281811021314183953288591506789509632337,337644682622688423273093138116352282962,121467801659600867667,15421421283807573,15131114779873627,69235813989854400959545846600029,119089606531404501342,126764729727234609503,4721985020816235739213540194724495855973,3268289863133344097525284802918,70581075010332554258768285503850,1051739546661867618931054,567179788214572678761046820105851254,3693336544184603000,423416291194941197707816867597506126676194572375528608274113383606788427616638,148995608959,123954087878666981764,148458738066,114098475411,673538884179569152825198728789557203114784662812889496,147386438041,311059716959742275538589418610991174045,122296565148254540191,127161046494980149665,1051739115552189626388898,8398524109233535368553402787,8345329897430965788102201764,8015285768086828388095988133,126372767029025149350,8068479389593587609841537447,8121673306248252010939912616,8148270264575584211489100201,27585295333006009325259093646643626,305740289611161949215212099532488085932,38682441475266792854423040603865357403099574,4692738435204877347167925724912043528636,1051738754028333201691078,128386126751916298697,8451413137669663191098036684,45110495644783211040979675639321038,38944454999495923014058473184825810,1041729071504341245628885,121503834854666342871,39025891611976700758224191554064856,319034273459795795980923271567020921306,126764681347112178139,123918058929422537181,4971874301383395579727426818526,8451413137669733559842214368,244591987909763624186192053007472300513,150607008226,127161042247548441059,3367337155829698736964179202532,68800059097207241285037682954726,4736606528769869814110629977566932472302,2439272292007333915841851488161085662433776,69235813985132034476676201386482,20402606582,8533844405090736984523903479,1870148243960,41945271053836209382297112546185722,69235813985132070505473220350460,70581075013579235536047716536831]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 11914936812979504457626881128757052917003049865202456331489956170859838980628110947474318199003639280096371189249808167836217124554134786982275751210865960806933901798995127981797765679977739551108203680678208322610295708879810274126231458617802568875702673249023632995003803093396139757995418585886336063910580362074491546153408345088471697429357850823048375181375660312523103348223217202201680523967482615585495723090025743808034005662557909776067923754734526629914574411828815362442846408816930332138132104302621139607334131665508922642836272394407146820545958230706281879250350709097389092450194500824726695126508500278060284700618044626990962265724826589223346498422401947836765447651429474819584086405768610481487560470520055457785261533688721364500435212727118373479520155667233766871279445946147453306275196551459519428450973782645343897183048390576903903807319356883248398556797904138842410495131711506906162102272934373751300357215191766025780264667072489218854802129060554654000373334403354512186432866705205522014007776762932593631469539868035684925895944020467756452281492908856837642897985638096122541619374221260670692224280551865300589783071375125378250921490178187474163025742725144970903184429052218191721113819890187484273606296338635588096661415174985565502056833719538463170563719205846721010751959280643015413049224276599545942046375414874409629102521292325395358233590459814807318769966269404932130978573918144840824991707220491122857108669156712607766679191071064494047151590984372653153468628574405734968053098062486297723760604096032337575985939072077628722442031625709572262255988766336089182619365146218742667923081448935007995065170457334019224400079765804627736223713841066913372441852352451538037189114187030645834275026239672161247379251640659017562415982697120325813052168432219690261677375861727352428809436568589516590235316257719227805394700160549475089946977097856333486064012089308435296461423214153011208813063650704520995728544549146176042826414090398182703908544156374605948365243728508508568773587417987683844262987938216452587156022564349166408150038018957984152546245570715577666177810625920093501876919589155575576217515176783405669018328035562348790014814984964636638866966879973857544196031925280038037429403435582834150449235803408618164330813926896230802729033568544279412984162720156642562067645468787127110619130623936667061996039492162738791129402243874695101934499430787804131622403475708588327728374568142441810657159498862872998337717335499278204484857936847099426490565726014696900708349722490768839038120582830263072495333044104960033336350663553683028971832166146993992737558778785619607495862605067097730176033911139697831214935493738188724068135895297422606407094690505891307026950918611938512385854008471102939088420136616090311110394566710949852838108988086745104209563300188002992133390410432852547598679093833961608640163871592849646313108234135455687309260418851804713957300244048287834991616030127688573659616652953008638079464086196857375419584517628927317091148144213263451965243118618659519212532363767981303121941295585340779574178254652956476067769066483573824835051531008850964980993029114262050488678550933789310456129482781032670644654057472236734424862031602546159727422726534057248452489314778479859202601536925001209077160030222594934689871235178137009739304345692670292741023187892756952733734419593438952309897938262073145990347291159462308593051043849551533570602132031805719350526291187145844139103369589310593268480337500521352560214200662491946)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [70581075010332608579074835452416,120674974606304743949,69235813991036703948119510979090,70525661661023181162414181553553287766111602086426,4736615763168766612058005986942802563612,120540926494,133427139105,93181479624075225660707078188822138465730928054823,721432659414742996290029622703245380099675493947675180,135576195632,69235815202176403069772645077554,69235818830280045900932190638645,147387617857,297765327136073585753056527721607205444,2439313500914829728055489241521398810153549,43893531317140859200334999466349135,297767761025218769955777777254577214034,76006292801014731719675900597689718104484476097110,329669233399475295934678516137870135898,46710264414,148457951845,1038482426519775446143599,297762730957926503398663511738679300720,1798197318257,1845984662154,1038482372476579113144971,1845986103948,1857798705805,271180767448148981820602349381258842767,42269611266746657269405941041074833,14808364562631199524194012085828302203164725910,271180036934751020713509114522490376857,244597423456874819511891398246761239194,1031694024579704590013085,536106819702074830901592862167765671,2414409313834970652469633836065380655841355858285231,64987088916301412103226778555056,8451637450077511537241461428,67237149145333539506497916461064902861678645088952,67237149145334869059041965596307346540899144569532,4833217762395335503453115126461,4991683760158820886944415486654,2432231873779438271,2432231880221889216,128386078372599272134,283144549279841255679351079270186554104,4575714142308998702820921643769,9833197860365142662722582444608522269206364668666198790914,124314375698778886917,147385455366,559878120757249813249022404493906702,2308597880853466532602515460541891543831312,4511417586620039443307191430479691748115,3961699507091521129016755229462,4337971620718603565688125330199,4833217761362263787724288037656,148459983644,123918058931033346846,4912455596463784758257938600735,297767842154853557047076794422966358817,225978739130287441632479847558395630374,303467979844908465599124267,69235813991036703948121926898476,8451637449356935600889205549,38682441475266792854423040459743572257477422,36347989608005851935649620457165615,34400759434139228051697736707478320,29857420400348812579478538015904561,27585869709377320450984302746440500,249909548939914125583305533325630411573,40891873363221060489675868710015799,37970849813664483375029323816407864,37971156855437289494456716139041593,29857420399141067405525622757692218,297762730957922875883280830919040045883,297767842154857184562459473043582358332,9902581780405981551575732933939101596444889925,3961659608259324778411347678022,4912437462133768681051288769351,321692972949234104031969997296585806664,2693854246634682870958395888457,236621000826574076888484617188686304074,3644650234838908665829292249931,3644650234838872628229737812812,3644650234838908665822849798989,3307908780684086572791647114062,4991683760158784831759117456207,4991683760158820886948710454096,288462110706147077643479683010251002705,4654951976229964090230272889683,4753999269073784576075503768404,4753999269073820604872522732373,4753999269073820613670763238230,4635142517454610866996138087255,4635142516864261006841076126552,4991675297235325671585865274201,273838817444890227954842297307277169498,3406956073380423191238183490395,3961620920271913868842934473565,3961659608259595000986596676446,4833217762395335503445597885279,4575694797429831507103957062496,4753999269073820613668615754593,4753999269073820613670764811106,4912455596463820795857493037923,4912455596463820787054957564772,4912455596463820795857494086501,4912455596463820795851050586982,3367337155829644687171580990311,3387146614605051960202073674600,27585315112239720600590357585597289,4753961791930654664802059719530,27585275498158020602459598824805227,24442929015951193115118181792209347267559658351,1810011362162,1810548298611,1834173502324,1869611307893,1881960846198,1894310384503,44785719597174923942692205560664952,44461201043516497215909049540088697,44947978874004137306083783570953082,44461379309302662587322272380752763,44785977091124784314196519618745212,45434994447018386152554990564086653,44786076203709068153779755927016318,45435113311025921607346067968168831,44461557650050641426996599906440064,350930876540270651635100593584320811905,38803245693227757678421519636638503999542146,146312172419,146312369028,146312631173,44217812128272677170821682524656519,44217990394058842542234905365320585,44218069622222537542325996582736779,44218049870799285927118155486925709,44218168734806821381909232891007887,528804429274477479485345816635347858,139865723795,139865789332,139865985941,139866051478,2836760639152245844196677129530331121488792,42269433000960491897992718200411034,42269789607494636109080268566762396,138790802333,138791064478,138792113055,343623854507069263137482427995545342881,145238234018,145239806883,43893293574614250444038526504080293,43893650181148394655126076870431655,45515886342906384077954306606961577,45516064608692549449367529447625643,144158790572,147387093933,44542588175880964269109152603313071,148459918256,148458935217,148459656114,148459852723,148460835764,44867027501375695995801217406473142,44867086978116139380684467528078264,148998230969,45029286778204909359192795416761275,45029366006368604359283886634177468,140939400125,140939924414,140940972991,142014452672,126296249811261002690,126332283006326477763,69235813992955435547764557419462,558093268712135992523297119877665736,127989809983096886217,8615846824533484254498001866,123125280256248845260,554523564621892117937061686239761358,554523564621893003380777224298435536,37202557447264359055945085551459665806037971,37676208563914387261949223494010927549879253,124710789224084607958,125539504332078912472,125503519518209741785,125539552713275216858,4586521565253371375722615702271308927965,127125013299914675167,127989761602974454752,8533633080181671171888518114,119053577583770801124,119089610778836276198,4391782442639717943107841208902993679335,7991968198422224904444122089,66314175145525175133471957423084,120711007801370219503,66314182399080092821248616272881,120674974607915553779,120711007802981028853,4451598676104735335811523324466564273144,543652193074331871110774166021542906,4480842665706313744695550046441532658684,4452309778207529479389299984479702160383]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 3675098535340504001655149316353650624617822480053045601567308496446591326917407361023056684504740732567104195112182787234298933368310593237915945719963829238249371248037549702496124919229082191189323287142156732639875560521490111324695494190343625524100567481163434353212190367377094073741854065122022402735120349328296016692973863556156963267783097070158679177377436456531494186579796704969619404519593135360670852931946014215196808093039355503826533133729153653189955207833496013579537628675435237584353674114133986078681312783561923483905212046050002624067773388097961702179661220448318851623114537625688937238347668535225206481964351854997624107872757991547726163827763172941649699769191761806857835175168388551449205241075600584514085435282429695491734377212044077282283309624074292782501695139076730385588097898229645323328692882427416035981503609582859803123068810610015046808501244588323593576084790106680334886246158911482437101268127101874628579088505873700129318202698714611711712661017142576541524980138272401859798302472487371734182722212467248632370252311766108077981088578685222706497499630644304685172289847016925053182103608225415378567594642602818801663040897590161183905636737130172429834098573442597616265611301985193060999817197466523796096108109903634598836059762410125110951244471904399010217809413771798516259053344005217846726359976779363488324193455407028622830238644936675699055241486821246662152179667485542691255993309543072830704025279227916188277353090068923045280236304603123253684366208265696074617836811581137224720979152096561903450328279087433347791543656889794494054579724294992477830430808653686206789614163507839302280504725777450523507579313912978569484382419199266951162329320937150414289448080841985041049298488257032310644791271922321842629443588377906348315053232803244598705930804444668369976246148461963809770016589757752450856742467737052919900263708111251420628472898651056215064822767754295007921267795406370398472617585080655988207352050628915102199300028956566310104588790818099640627150590463329265617644236328809444829673370755985229977330038016208440905363781701507734136913199858071222771855898450918191660010681288873649820700664705311863937020590686443209903142247980444654889654473744177273087885653579337449366124925070090622484665653768805797998788229721294489442619059574711429866613947758699128224062891742812961255062403481814879961978732846347112943161671016690924558665819447737632778969067957413496768091337268733435837786357992851326319668270775289209377162590711374246020785720360461430940372969716121189141591103106448518597382535437036351024896443273974561300101375874928204017971079200288216162381769847590550113908042251315022873138065399425207250649807074788198716947556624545903049020536774002117865424291186208867750272900105053485319011472844294402944713039652893394355604522443453622783753438490698173581232666044559129644297838361515642637449827745693882039341996018642398610327027469215561827799348703821740623430743424363922221546477523648431096396233574898818087349365619208923275622334820335602822923862215456425552200320441206633476837290052523684883666557508477759575480844506502921389902035551960608445573092914107617993618329851319924131514451540312177986129766751648023309948915403916582845069184171414870448505874143295783996972374606152854843591808363952728512328901856851062173240623596488119382017606707631929238213137840584903330557064774082826589906683513324140065486459216643157250855699726683124817608530482484440522693161494389796052782183729458291704935964732208278272086734102550218022944216048477119976818179489226166776168448640464653417841432474991012181409171044998007838325080439058413535669283332589684821419867561144298798164581103690294143432313943711003970233)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [36472992052585609469737219363277668569781248,3049092192575986951805936803254530428998658,2967424424514961720574726897470906058249221,2989202495997901782236382872346539223782408,3010980567480841843898038847222172389315595,4476666850645913939685159310349,304413576891686011279253352534727824403,3961699507091521096030601090069,281815159004980933183323050765439996950,281815159004980933183323050757386933271,2308629782568803804637782431802339120911384,281811264752620426047860531181550572569,40080557174451183692190109838808091,297767842154864438560189090580207244316,36186334530542978556260243550868510,297767842154864438117377160818630595615,297767842154864438560189097180766671904,26773998937976510772478590708945953,40729594281769217737377141439009826,297767761342142300788023589052633584675,220661827365028850651958753277446886437,4912454387537766925862673224743,271180036934749811787599425701745005610,3005520094411442905564027346306787143685164,2983742022928502843902371371431153978151982,3016409130152912936394855333744603726451760,2983762629694529639861422054052716298441778,3005544026357473576047363135114132470993972,3049100169323353699370675084865398802060342,2983765954874533514385707160238499305460792,2940209811908653391062395210487232974394426,38803229741518084215638617454737763683701820,2967408469316297797656129390274429104002111,2967429076082324593615180072895991424291906,2967432401262328468139465179081774431310917,2836744687442572381413774947629590805648456,343619473387689757902320179812118107211,3054520755248058044302753289776961766134862,1388512248159575844715641113946952346637395,29856826167367814509814035403674709,271180767448147772599634829572731311190,10750206116544714448488429659591839153550267479,8609073220688910302936017921539738219964535896,10750184348445281331092560629594995633025979482,9278111914186125189591546844328878103845934171,82219102072701312600732266696320590943954699818077,51686558983757470423317488720398697104027657760684644564711106397311079518,32453905642403498421548423659656288,70525929286303105069512822392287519258239967695975,281811994919366157507995793282596869224,199138920914074981077034114235669564068797784888425,32534807445445820095348199389926506,8207632574555659469516999989277182159923975277,659893331653958006471979160826178525357322985371863069931754394735,4393631044447306821267556670860109386864,69909253375505328485190044750963,8533844406189608695457748085,167569943760169691355388315489388389642125687402751720526975,69691375927705657841269740213377,271180036964486970131713954655714940034,8207183557138646914501284995,536106185865892761024736409835115660,1051738321682768973370517,8615833542823685997053449378,8424816769656296485252338852,69909257002875334939249959605419,8615847119681389467405227180,68344497162750221343874805241007,29856974733472189069246165476152497,317876058045839865010221306329915910777189340338,4599141441955840374487616624550612145334,565232676908339335781865885956936914,4481356459755930396146809793182886368475,64551321932919614194987965715677,294727530660697443936856554168427346972708541665,294727666776302830563088600477441325378564101346,35977498385779124400027877814061264023950563,2308641084900990620323822835560223750755556,2308641084900990619114897015945594576049381,1051739150345117590459623,8534839054684247048303482091,536331471165347983907667657294451949,1017796322570415821774348220733730021187127873902843118,294727530658702790448706479212510936069841196274,5394935110573593478519119002736637102734289342815338763508,70580908382810644895949970019575,3383846881462420180824563228676348761434279229690983945593521900197137,559878120758468183801602772959040792,1393962083591657975272665940582864705295642,366887455121130308600791643515655132444,2989207147565264664949718650439538203858208,359576782283967649014792691971842217250,294816733641491566429422697041518065763058029863,559878120776602071095822210579633448,3644632099475280368362979759401,2439314167962716772951626198374783740024106,281816538684202956582497904739791148331,38944762012252738395109119047931181,565394975812547989158280073147684144,38944762012252738395126713922524466,3010980567156293577258751758876491555902772,8424816769656296485252338997,8478009210553350222332925240,658560318515705160008296009703722559315198462221194554,112692685562221422453917425194896618833640752834509375247127871,22068053987224314990913578076607809,1041729107541934894617924,1048517509358860717888837,69909257002875335211928843457863,2415424210763712664900197061251545480655434357511497,8507248038050211569595913549,8507248038050141200851735887,38803245693227757678420338630653635521320273,29856974723800044138110248872809810,11245428567147088903118171043138317053384285117648492795518427174227,329669314529093158654852810641228862804,308768000409546273543840592496211931698878584152,69909260629505039838295317288283,297767842154853557047076814216054707548,38944762048520955705412350458697053,297767842154857184562441458645072876896,13756446302973850463474716114629110561622202650696199542115,570911811031784087508575155484431716,51427535058807914099621279434855414855743329600947376201012581,5437342174301557785908100207974,4763902792930310916362976630119,225978901399467791160198382917081765224,38803245692984348953718776250015560152552812,8315993670927267670549730670,38803245692984348953718776664379711219471727,38803245692984348953718776105847593370555761,2444734753725736317776385993259233131206002,2967432401262328474184094277154920304842099,2967432401262328474184832146917868686906740,570911811031785120832488057880515960,570911811031784087796805531636143484,70581019604872646338391249360255,70581019604872646303198287336833,2314066324828095947806450144005434138006914,2603980011265027247874289103612081790124677924918662,297762730888598233683335595109912679815,123917962174010103176,2308629782568803804637782431841925297608073,24665990914442893041162545829457291687306368394,111085747517962432178375463102555456231118549840726582411826571,5546280894216463989604055258512,38803229741518044597930287319503132826178961,36707063115275621959351566169146685707621778,64551321932919614194987965715859,2480176932105460650536326337691348284594528112973212,9634907500484796991928062791745024442418075040,985574056089770304439594279225908591334819,536106195769413075307653264970978725,313862054662939795986257278021062068255519806894,4753999269073820604871717426613,78929162238536244981332957377750120760780532749754,69451851455214804730136551855547,1050912258384876745963869375185738242725308,40242836246230733993472114470327743,271180767418438420582623331999615292865,50303992474967955330046061768680223946311048926077498374092230723076023418676680131,362234994718233369408034506071582578117,4480842665567664460295587455649072649670,281811021314183953288591506789241198024,34400759436557670040780546606634443,8151539913789796376506340813,36707063115356751597766172256314547610162638,366887292782708737477606301156369896912,3383846880056006077180755773319852096607883963427265065744306881271266,36429030089346940816746071636841955,70525617059532784101078759544995407638872422356456,35536663516926800410136914683991529,2432104332041426410,5787361725185962923444386732569228795352118230907041453547,20317609429012212009515594662793987676847850923271230960,2221506862812869276928591581545175930639857,70580908382810644902549455967736,4446893415671782936603391170041,266525873056977352870041367201475204604,32454083905769155516292615970756095]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 385750503451162179701357441037361271424249402095864641382455355918733233261610039724191681172978860676148063203658028680319732789892533087323996285296870959698109942310135072931128306464231110717504003620607858531250813223996705877759055677928501470505223749681052019709205979434293774725682610276935456395126865635251356854516842219032701928602331789075557624908999680364005364200160004278761011065632310565869862836644731396233622251188936152227301580130286969581269690651874818494749107290813838147439417156228640507482827291615928363165625258347770785671486671493980562950570054580189880221288896775821413762521334171426228194457264535644129134854647897443968398216879830232318204029600162240528689820086514012693167428482874792822242754884296690227038372481431779535342850215111853921555055342298041666611413047233364042203036562317353386694974200366270491529574628512127865406856316242658847780746383424757522376862881787844800832584076053904199041816055954573080551403505050163163208468103094212315433530146095333966819587819091662283964674233921885005118746324382516235971201756153833838958713457781357409975519231090997813018580464129485252082993508080497732579102238941989706876436329315348331541856720835353517259679938451638250474832012962240047286806802620424329266465866167470321907782282945897215395216115396762073763048922613953896735270965121473764554868339797332607426027329003571731022807638269393247971214769496239303499650266995691262697678773383021278466166573061800126447668591618483222140161620561349303021442413576366557151171850729275029652350129493689221539139723361621988399111122523033224916871983205290820019917927962133440097348006669572909668790358786036181850291462638481864169021814048882465686813390033252400578032159853998598647712901808952324764970188223634721439502450130640541764612685382548079680990505252601136552579937331486243978631320749444003668247248273076021520050320496613250676585298358653035488687353586506929350790197468777085178742526787877777659584984694237438010118402210828136514280618443104694721818940554034103338542252307481007069980882498158985270695106457931041366498547826301107094058136343988011366912703448174733444779361253998234124035265999326887932847874388362494914641650188786418659834412629983207747277028365803538068316536165853018675947513846567676469921012845091838279486969809952080643708837821918714163372888962962683838254730258566602312677198377669927720081321366629813055721915491082471330698888502621002320824145811130346778002795811239121875139083406441700524458731547255895277474440685713488261723892109263421159769885324594002671218217383414261038354983025861207775260892829689490800832838174378109821266796453752617366086231401367610493913205603573308886737556580069784832746458233000893010468856374380022279047343772598263523699664520790995248106341576555808200512413247859186498765588696764185439817644165503041326714369274473366934036931367286448617425157713559042736378460489004937717199690516967622990248304793897831592200872386052161688455683101781977649708423820002581880530639799958860323396923058297014403634639189238407855617674193575205069021302844967504111766972225474834415635967010359035545104303251544311079122033438737922189191126074276346563873095636061620277283723064341248473782118766408961643500230338314517028329262950405573174865808992346917252355952215245706979589993398489280535563664342109474045476438162772057436582577169764660351473640441170372180813803875787352885480981749366367336109135105389)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [8609122225337674333951574607970674652257195522,568949567130793450269223302164747815,362231911494812392124038972763471189546,330331980851130362544312008465672574510,50021930196620957218560008891759213867010840393587260508083762,8615833542823565050775148094,536331471165347834514038716812334659,169747532535725767129959077152423266766460744728964442986058,1050912258384876745964016805034154018477643,20721134342739961807856332660207918306452727627778201172,123125231877737223765,646592081830620745672399137192118480239391419050759768,2308597880853466532602515460522100334532185,1372732979388072375824266871941022148108527314636876199816697457,8451637450077722649916708487,225080656611152437500121672435937663241602043806310261243976896181812149450522065392255922931340957,10036495149930434743285329282472013997789681311,24710450832753401565299430450716055372385064610,24309206231140994860516101056755233255442978467,93546855044315597540702737833491699019317717767847,1892527067617583813313246270163431794939503961323652018329375584222745473101952880514856237656570959552,2308629783298970550369242567064440167208643,69235817621356081910089396623050,70580937397474190655024633321168,2221485593217756065636497792787388205635288,8533844848983805534307718873,70580937397621764607614309734111,1344001663643647761019131606672297833674544067019380453,271177359656683338692977124710313367271,763329525647677168135634400165357559946643288877799147,302790409756199321462750874081383921172374198008,1860304876242477933442474120970384705082980071804731204418248390988079830870169338,32453915545923812704590622852650755,24309146319506475017446964848461298367667738403,285804384960600704945160139231764879141,4736600849695190477954437376736152622896,1022712426550571871016938440611848932406154159195102843170468080517624261939373187968403773242,29856974723795912049418941108754263,37451935249949212018399276176320704443750232,20185907669395317475013676685448999148990704952178480986,362234832528289651517136359332399617911,8523184647871660060526869648391819495833412950315566916283002141368161746938178935050052466633811225676410584496707500,1043087262344461243819116490793527113010667712072266243098911138883025927886737626033194178483,227087114043296522059937497680371105820960295363877572680913855526055722194874,1050912258384876745963869231070550166869948,8073828106687545720126447846500142990609881024,659898153056634926764460675364199457749967191645405302810138286018,124841914665683830694652450145539475130307151759352975437388651964391069225115794419750873,572047147277977403766145658371523425534966952373215827349374420048504601255247326662923536366592577659072150589123936225695722,40242836246231324739686424162867179,571981239380907124456129465220125900535971091077328798371138914673154796492211559535382339574861700044845989931939439315097595,577745123977866449919271924361997419575657558409222142,8507037007568299095548762111]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 15090455214570209408205447049808408593544572263876030526882520342079197988701962117700731613352079239724965214217890330468595542003640369997378686984246332182886690512757288639814710712526149564798661045591000328620378880150737682550929278449519541063926444967220563722087009498204850681363118431649052550477513887223062774721419876623150327303338183426159331501271128346243429891918976537036326351249333212612784429189702197277326694351265245511522105086367310335789154292363908957171849388392572973000824855603146573603183343326011933484695507745484271180406285146189516847207282938575692563954793752169372968987298172629425723965449011785789210171858355191420894823823225208413811193947862774408546878196160469899973320083800935159336013887977652529909006599635666197295670068682549509857013968673209343510789295330345424509447542119598699424911428984149499177765634311163943885344415100947006592480657359605712170494859961341269421919991451551076199129411021496961256874227310806450723584390604901567140162019954294857633114948418711609124957864091892470543593997969655600379006936095132841420795012318424396465971962780600450285791455010294698303946720847373416945361317569400765287396508070012914107493145888506950015715117839051881471834569376491647373370882469531552527738019966524505469284923395440227661202981215735569858901318028405922066926195021298856187110283713439449380724871955907051316133495497921124079564608933378434629325515426222602097149571642630650854095359913695071522359698176401288244244412244236372713383602377260272475529262577135680992880687321350151602771807335400454200729945896135673976632792265702000408603894629808508563651157521432807763479738099069550079540009110030777840118292552913406235054521437710592761118143146927290588836696792266311980989502360949525642518998467394186379658505636297095316243943332802970532635352301658431414671258203249600471603520414215865259251903530184182383390918104777076252585244321852884199495675959995197553351933932207783470224823359047828679010970625699098432136508674876893038406077662013170034550643343059559850556280445346281283459411729754820846263756980278017133574257100451901226168602600895337385742426978860847748955534307582956096119477800966514981152745287436057254028392164986450052716573394104687864672560703153098577438255818658346365169569175221318851254754131948864261588405386840444572510505132980823864494479157487288177382062889649908806398853648567782718145753371890372229352315159986359837398182219855776708647880471296089314850934679586312759723908878985637792254370950335602336491340129024288571621550226046036842730743128594519535083362425097942210307645119524464854067538576678054925248144936846885451389317321498007065089936289567956226657845619318281497754183941272482946466848971246478669850048760736731914807367329246834131458365243385838276715647768656049781772853965579713770716749709361534003239134381194875840706354781788857670221308895072942832725272884307554058139464792956825202921397983827363768638395364522271895333242756851407095961367356891076635524993532443319778953494681538)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2221526136619016140598567471888444362070016,416363076201001368975247057946955156679270721958679512027591612425,128285187791122649653756601948897024075,80390663881311664796666471794736194827880965707854,1017796322570415821774185911929627829851608266529937487,4480842665567664460295587455649072650335,4446990139331046305493632948387,578199712603116866558250497722914980,2967419105087613117273942953059006972074149,4736724327786591513478630894235364530342,362234426592839871549865009257445628072,8523184196511127948723018121829135053466692852866031672177625764638013687173787462248540474491257728428183636530010281,8615837084598515163938789546,367550121552175152984178522314863155372,5517642511820844988011980219492149593058951257044940593326,6277859095411165738428906736566172373154893040637814347951,8663553843585783280916762198105856360400069818230158767199111251421209888215503047949247057654449438416597731600603316,2432231875926923445,559878120757253355600389289494288570,4453598765664889211439053914544022591686,1053955363639952077820746205814300372312862872810457224114366462804655144605039475822966281287838547001285472786656,20317609429012212009515675881577383887703612647507335396,570896480361783624690214555511232743,297767842768886324823196555219233151208,5467052735244370857320381159657,29856945022911246220119567628671211,297767274564311812705121484557294508269,3644650234838350151290476468462,244591987919657471765626453498810243311,8774371986013142757529152669269434496239975234463229041225333908061631764701067861373020673633709140982484967872370935,66682525770471857228830071730486387371725606472840986821235126856645990398586567888358352542176670211644764554320763001085,265863855385806542224169224209858533647,218009618266499769525369364722789521687,38803229741518044597930287319514127942457624,32453915510862602248077800548440346,39144720667606719472052461241366227290860451203436402298672825654594941728973798074400945937722561675436735913638520617851006140651814,29856964829951874786206165306415400,281815158975264327168581900466495166868,20742921027256411872955977547699229174990046990189001404225115742330370986284214407116101068992664939769274528347284679268767,20743062246510147033439881242267613935169768851460629298006404620629798710151601577389301076702239542333063432677396928633256,8533844848983537252933605801,4534716612285123629535791696086573930022830892831488104214396081808284552607875480701594971185351226860215942889420337003137964483,4736722380526687740442578940262826285511,20742921027256411671116898976390579854646702807764455375000506584530003131117591065551239188126603462610610051505577259014605,38803245692984348953718776574292325509274065,2047259024834646872319203419518777851288019,320673551709034245915053762489272133966728816258551007630727787762441762637171335596252629957054810310740771556436857670840635623808801242,1499421615843200897128782132910404189864302581551013349402125690705811338465374813648925923811,21382311137173574701145194778764759364385955043299949408037349050204168464947720327890261317466379477729442949760438110877316996455145882450500095]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1438571064704090667952524154178133667860090500775630815482777548580103036543559637442144788026202411840543078475106429990425957345939368053209151956111319845245046619387816907736473956899104878698854380635778827941051658969203524106523159363683554935204855106331136641791831513796753566918997571547542743378705734176791400032295938355078641692998233221307413683934066628867836251881436192097293178406903240855262258686803343056749741159157988032445273376233148527338870530878685836751978308919732271405366534957602521277659736182481328947256388208652634386063725409843036764205253430730262141437655316748631827785922503566202268108427248458067639796051374365614360966112773265074981929600121362418884971741197335706203114771814658848439282832844964632631371518471744534548175847753236624591957604470248245931663291693077976202911317524608075086592096811647797704003895992589337587768426119740810045208203456956990902495721270303295073865944344116844217042011447338381801053472150510903186954006610230474351538984056450776643024543673048519979673657627357328987034502266272357742007044541955808960969978706129374492083252670919719582865606411120622967430756988409722393021527991547523552837970532774607838736199196459072754369890285162925239064585361155804531271155059247029634008373990386911590481252283638498298213455138821645416691573200449454061572213033670999001980908599829176770246751075163083741951034744947882226653517998365015801364831369348479605896405728305080927940383774478718308438100438332714602155573101316727766999457315738584132348023795269325020169868037612874736525068398222452339936352540731654709421276024866918289926423857219336430830386522227081268843714269581585735016739640931746282108133462094104222686608662584010054257168010693360804278931735571534140015822239934299895756810745220319015328004312913491008337938591597397736888318264266360631549984225192774111530145257633594719830701437166737483481637106014240800786217333309425500181251656787747628409619082104146834373489251366253237208938607427892963366874966808928271257816165653322765939976459544121139511775983478226287977723048548911952387720378143499763341230676230938919940579732220318429568863967454509120527772313443243061015507692018441606986617316028259611270422736036546670811369300503339146381118777281702266300911598308845124184384575611866058941955710418500373876090957549483359872922939222688234068892978418712692927415440513388769452594152238427874511391909869218433495196741539580892789432353103045062632697612229282263345090156595481433371785167841440134663481290858040975487789494573241446813290735332312832651480053530803952148930623704902501777909837936684219346958024949601810221052495179781633519403595537402950196673367918308771135568540296514921106473194442520575601448169453255071525903444446350199758409373548029835126359381340147253435341137695621053214945924005646419862148587610763863495670075188134191827225860946573723665672146402953291885451244455881738866)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2439314162932590058354257566241443509443198,1312278362847324381236884788419064779250303,4736724327756878534389499069343697640064,40242836246230734317731287641004685,745381921771748464978691547244665941583890739371448977,1785934792839017549474671853320601696574098,14630377834236886753281142166630309551830833812,367550365178822037176870511019734178533,297767274564311812705121484555415460753,173989520266925567022031191298325113652765896241363303209302529001444929378241817343388856741734673645390302902230272155108613027,4824324571458805870954524049629575459884623750558214708809555893908567577923208160557071970307848404379237652451847599663226133414,71193745187807467964430669329576819773475791082584883470843978235314385432639181481263068243916230404086009029204417551271,294861819739838949280120990842162060450134334376,70294111195807987918768789922954662829901280150878896328421324805261302225579889273499975972721970940604024319503824427945,368942857983489192410370102215510230938269928206172158456750195488767301863747407243082465574787119594189540100358396456500042666,375035149791860123498310953694340248841328505764370974173677518786016225635781252606207409338199535659344940710381011726632065963,3022381925430741795655898648171870962611607295260616595496071619867941089657693951293592512196384959718148229376981378935363089832876,3105562016254366241443251073696163473714700407521891092751186007286379728891862719984791744379509147061069965705823486090232314567597,3039017943595466684813369133276729464832225917712871494947094497351628817504527705031832358633009797186732576642749800366336934779822,3061199301148433203689996446749874134459717414315878027548458333996545787966972710016152153881842913811511706330441028940968728042415,370973621919612836106350386041786903572622787392238430362392636587850276454425355697457446829257924949241340303699268213210717104,294861819739838462502290503202071885714492857265,366235172735324334149063057113808000759132782624750462582560274023323335742843475970582490568826045787453806495903900780885810098,373681307167777694367657431143489133751759932973660126236582558053294242575329286969957421835218998755977073908153763888824949683,379773598976148625455598282622319151654818510531858941953509881350543166347363132333082365598631414821132474518176379158956972980,8774371986013142753701296998387510274167569225214298733699455858548366905574256269153749238745208950205033887643573173,70971833088608760806912063122562957424136546851509534708949828503362100425958277992417446110736555193527936054465046617014,570245937173771771099262120572378095883868407605638960533864004176998240076174199849527025762278791706317497151844168836946871,37572784663285785039942471425247932521978808,581468334650777202305463063962359321962663784552729142347621940184492632469550501139687598701693816610542229651567979729623993,29856974723800044570451415052884922,766326700130482525268678488385606383300351051720039356,28272963882778205114601128186436469010245908616942985019945319237927410624,27585315107403574456169878897957825,1040427758363174798428102797576793791035178941328745301659092466808629620620379331188615375057142279271821527325634,1047041254276265912797839574937352564104268863386471130415004198184464321235102068565409151436593787939559456218051,3644646609242095474844290685892,1354653332519967716377933132051900253568992336803495342707416010,2463368503631960425513756450313041809813645417356238,4823762095400806737309122141290984301263140010695259632976249978724057874831219020653643431512094415662257974320248725619104390101,570245947289005549329907330849637921592611764128453276373665392613871163439020065282565851400145671531436621132685408473291740,35992595757355279197165471851247510325664734,1038482426398829167844319,4391782118101368126008310622396088425441,34400878286054996355003299541556194,362235157135993127840170233060392803299,36348613544293647046421249882332132,69691383182590831029883487755237,281811264752619217122040870372619066342,249909548930010604531134713779545873383,297767842471780715394705284837880634344,29856974733472189069246165207653353,2532094851959754307276258204850717659340004360591761261917883011427762024692767108640015667194232536788775210994098084843,1050918240397635589228058185174552110177260,78929697489089446493202874525394299325316730723309,659898153056634926764237640688295488628917325199650208854515817454,9813313462074177831624325170201833363219520495,362233209648263652449639572424784387056,1116254448688469282808046657394658097765361,50825570825317549923736213128290355071053995591804156826622962,11419293828651806340417814676939904664635186163,1393962083348150193603015755314243567000564,27720594975988344978019713341515456845696363917570279337163175709941537781,126764632968600558582,69017936546041208619382311558135,4536115777825355249546074102777,2989207147565225049659240118405368676785146,26773998929514030035090420015406076,2967429076082324593615475382930757362555902,3010985219048204716938787332682023693622271]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 254954270165061020130480320739557685926036804414067980871245320329521100864605294359447594414584981622695122546347866210370304971407667695454036093079698174740120860741521330926789310086219778433633322897494142806187478275130053665423477108259652121817424230617974483854360692732784017125331151315534722356988925234682294267291460915444035224457030092272546415862444908955084676441733802220788311731262395898132745499476138226167114189180302199032567082735928695397438499679587053669842239301077708338641752881747352388418640723379561377481430363176454196443831374163146377770033883977156990811690861883425997894375560176617941224491789400158677779308586239301856870152841826403573680095253414480833896139154139728466826629541190808773364724866369071561516556184977789788448834193754239969033560318977195116851729300005269797693989429832615833994126989087101489219671397914779262701754415825512759649211352217090830929628531679475961862296428095044655991066131706123678243578127331875394996244050575639198934081868224094040539694964680357649334933411096353459253103725130913953636098139366538637608313239076296341206673949143072047818805894544150707991918678611611190469116554093469933160015844716417905411103795660912405099375643894651252622842120940249938258888470399690462847416709043063306967283513007271339342613244100745053015095619665672771153198303697113921243376129152340441060107497953991002233206589540115707212032350194637242996170125557686260718435272105167894705236398910952330876478815142563113095290790353283818490162914720022553231048298645965289852498386486735595977308908987625849576986466878199082246071468802456514955990695070498819433063948038686561254178504859967987263412756664701447320323596768023547631879151909107437716595712205719010990078891211800669992290231420782134645822817559496565256210215489317101317559115091154534819477156726412982530406140062798291941491117824782649200136095196062823512484402224649845860105468484709305680621505469802075493585267725634399511188858104704529920358660200724927924303016730969868555425068798516511729345351029310374316441716262346209250959610127022340911300608777255899168530405491292092106935161626928235477121690884333373316915252079048485822497714633900971184213162496720261784587804142688231588384007075641327982714241824523982755170222674847445205304087757795778680375707010691759949219546067094756773013655947006937767526161153557636953668806498522688679606810052698979251481045614596794122002050969741602538721037925922123494279825008493279067025181153092320602778912901215907260084819702292292644551629068743484182236507923744440623450173468806851665093118784748985478263965084907677443471377033108799842091744407197905400692960349442494687414743503817932124574680394356869693340832885522752317996399599860018806037085127434884084052831971655771338445239936616932613667147254625840238226941222739190568019774747736119847775734228740406766675777554879206671831395261939301673514409578606694119273235014756284822896966753436728010745597351252508878319747750232325530946461805521486748330375030227231397)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2814930727371564408624263551956179493166081,34401264523347253393620483181911043,4912455596463262281318677257221,8073811773133933515080201604500791545171811335,1017796328190263517451947214265233930009062609401256969,1017796328190263517451947144930920323470850181652651021,51427535058807914099621279434855414852116256994198309324037135,69610099753108607077657971557437653307282332934553855723934343237563280344582034238549823190183385154628061018529665752087,320710428232214065009620301541840442885527940072780821058842078079104601982536661541250256569171610259228167455578519303478166102854442009,4912451969686253803995791793180,8533844848983805534306933790,588838156498144877452416627231493872724550779937236938905200490266736322178049281885261401887083158028686978316446812195626017,71202099645786557759028875809062394172841057523820467495753983892427654007936096647666534138493177094425100582491881839655,8774371986159931150082439645208207091703246605900981467837975442449816577719360807833890811071613032554154437793389612,8774371986013142753701296998387510274167569225214298733699455956640057065407432622599719969884273924867398418651257905,8098353670656407460578925618,588838136321857183952155973591681668788563638458958035923482238779020704154453711838123886742092943899403655302300791392541753,64987076826748068051752457444410,4391782442520873281484805473250570247227,2221506862813077259319000716537446445882429,1377629859613007761030332581270588246301765,36467540884518284819728462971776450137529415,69691375926674459633988532280396,575864912923264636514001330395261289759963702587740253124208068023347167974866392304443779530671405210201492769862872853486671,588838166586293383821188547776099972340905766519277552000445022401320627597580335475650290070585288456183048996874326166838353,71879656544339757223563226182624463755833208720315391316656023549496764926898588447925062003503123887327006682404054211667,581401256654495242711865727891010087860771554865227978221680875672623435653829967583333142346013229177158545096010286076370004,38268557045504173240084190248255092212899144991282766689071110703533877419326082255417380767790621476557707607149718732466315937815639,294816711862090774274803604225770937489079508063,70990108233261118352048372585925770115001607425864400053458708555794870800014130847930342487822253781705678304750289919073,35977523641029914675016332116496416403201123,8690642723121028804251790689645607882504369028635850033062009061895099393960596916345590644531903625791607391761046628,2439314167963033696482015632252418683575398,36429267793178329651171461800500328,69691375927707477293315879181421,2532114555217857095732058560457480953361791658347054848228693804850100476308040174512669343085088400843545298764721921137,8609073220688910203893560485921865504603774066,8775371526176727516350958561636385708140764824815757167388488449325712057321975713326755016798287964912260917198167155,10750184345786581950621993501743243002634050676,71879662700903482286530551767303857419493375941578497244735683209536017516112412426126723445562420500985417493816354643065,2432104332041428091,39017177862834100733358750647547337863333572797936243977576413524247572999030321516909500651861349826463909414321579301521018973166716,24665990920427745792970289903944241071243271297,11280538137644085665926741493128881300747168591691749170306,11419370053895838861995490939502920824040463494,588838136321855981388261174863767486739574399211307551921253024703331042415448268371427613151550494430488722511737426838396042,93546855033423901963948141558262655476187488590991,2967430407258055697222784023499687776328848,588838196845802529601936990229031958772571512364146619623257611530889935465830820680341884286805384173932747209455795043409043,5517642507435715595256039849918410140764837399897612065942,1318096325729566054259238953730192214899395634819865807281036443,8774371986013142753701296998387510274167569225214298733699455858548361424943116278267805974927086264143710177896537296,8774372888293850758081128308254941333407332246585040567246345777887961017529152579982859156564990787103432489935412435,45200257737617880965214095341021518749782151817177542351920341,2439314165528827616885910400875477365431511,2967432401262328468137103725624361966476504,8207183557138646914501287129,2532110859325752014107685213642137856067811671702323080019589111580424229279959923117649697103646718005441889806332304602,70285922962938245009214405673480536296683507913264748015792594950857103097872570262134795863842141020009300710837276744923,3010979238090566973903397581733790868413660,2945645023641746788918429657106891371814109,3049090863185712081811295537766148908096734,8262797686615782008771681503,71879655309419665438321025010814932577375398283881883438105877610327792113889617994840373084223933256390658331934575402208,302755782596620202663749624395686829951457271009,2480176575309873022230741349511995960438959743540450,36961719938346082205157234509979834155900131,24309168112203766376270893918418161478978870500,2480176575309873022311960132908206816200683979644133,294727699442745197566566350576340563532770811110,48970095653332684182216737507174433220174298247933018228453075399862622880733961452,588838186758888943068073981936931613757790157849896640809170695706332429413136316378008209765469803053360110598417133084974342,44866601641539258293760081205140743,588904518302628993747773448685527497002368876488498069075135819977481387176369793475711441208673243705407449998686515397500185,2967432401262328458466435182585465026747704,367550689291269701597495466811256315205,27585275498158020602459598824316230,3451289536471875285792967158278383979812665387727286564490105255632207,2836744687848180955778478220884900090125676,588838136294765899270725836888395646287714116345491744575262952893170413730675180336639546397399621051502206764655480534048172,588838136294765899270725836888395646287714116345491744575262952893170413730675180336639546397399601238415030585038088798576086,2003697564794524332503186491130106107829719,297767842768954025997260547760104414680,32453598575241921600385743707184601,2415141491901328809888616736767708246830924091727326,39516429670107445274082330371668649987677443840265535567266316933388793085891694761801905779854641975453969409823012255347953557937636,3961619713264771834852264877541,40242836246231619887554211526122983,2221512846935236456656227658968276119854568,4823762012526722246825786055789737134441920955801505356459406737711705907693342999708169863715226829242044538867926628519240637943,40891863462119040783928672781082105,297767842154857184562405401256725061114,200727545010051708318226468935083859452,8774371986013142753701296998387510274167569225214298733699455858548360328415442198744903099843000889004913002935328254,2432113143168802303]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 4312276703059602295765848557758994959827770776662616295565945737714287781934287481636197895665226430233077686441071559060676419418074731513247656798298985987660575868899349937388697377575697898754586786811130522893741353220286225963212717380224839488279888936260137121549834570841960750333914517510605296625654141965206400836788244622765845325061486047035319698033233838715499200474255200595864609129707730069450357535715219154367806848702168829112828366608531882219754484284990600133839230796270103985962638770872577489856538932054774302750070050005456190962164624868279382165374521811123201836725844539751662094348559471669567432769099898155594404922389876130180243879625742718398484604514878287117216479045536638387817403791787714915951597853601893540548016851503850594943477522879683707995329591297810436918970844238223465178224003970390748411763195995301214589691689740653285312418200894638556403403537284195623535033544791438072302706454810018924781284447300242198263924296711734927558889313209812744213273719575462592591803461059423573651981355179321546745608488478643007546530069502693696968546968592604180799195031109685115757103741629154689858360961814099729524613101088842505513653316241475457966168074548055114408557605719659433817531848315920327413749590915202547065973264629583161652272178746498640203525285868691292382165089998771690696365495262226545101521126483337108732119680840530489551104583395956828743921239668387659223662128993763942134597841453211531094083822499319988636882051665447564837591015304174097299715881402205717960075165220264133235013944391076981696894847994554430933139305976502481856617248361349524643629978234570552398883309158507522615344668520566308572902551116279815092164592128625102040224306810213177209243480573612263536557797477017865366444878599363851262162750201839237336827921609235606724901995039196078871264559901313651222145230884140630595970439247114030457456410055999521977317458295632746990419146329912541170806251662184135400300753704973756137014676169667530104955930490024273350053279698712735842821715626777685352186444865422432949370247821352643621496177759085477350986966851973111400010804446634133021168289515996279494313748430701932174432348614814359537352510667795594925148203812661836868184697664930015294667654612040937840679073697074605324779820619870739746885567978980009871315936619334453153857752204999597112227501193931373006673935797980851782896430347181971470556060564586263215341924483656214338414054403418521605332071457377238390897876242611795745596398688617953042503987614277848744664995616830855648734426846814685123054964440358381952511537255518481896967313562210813542285850579067074632494942814638050007128506248230824008928455773467365237316311222014024325163606454921051700084944321042933125145701634215482785893731698423871133651069996763487482597954003798872735357279727820567784219316200974153443956884698589869323324163278632164446890971575162869029447160633921485339540615710700017200578949079399272886922241964089255280942031708536126860893048823084334518626624021157936197901046593039842941700100952530224370073850133887996206)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [199141017445507029897238936951423518152067944717863,71879655309419665438321025010790484165980727092955535226465944401998880674060394700808475249183736971342152800078212996896,4824298377105951946973604900671743870792917483184433631111800660088852245895857586463007601123903570365961990165576554322809954089,265865153628381021273888074220221734698,588838156498144877452416627231493872724550779937236938905200485329820645972169093879925803702262461367034405685603018498744108,329669314529127012267150834990901010221,21724292802911627330506937575540898069272032747600964281652797486172783001028120468246260826362301549953538926785288943467209027921263861562449717,588840859790989156162818445421685422573792499845498168871404234397282564901208333891955331632400610436449660940486024919883703,588838136312005479839162555060697726714538495760037617103636663036343969064386837928553310498696927866767493601535769840820154,71879655309419665438321025010790484166830659561025308712922047159205782628872147983609492751072326169875177497037277077445,801575936107807039597281593593184273769411073295352445001218758243387813949920446889332144447206683257814498063569335249883522765242438493530464593494529435221729237,177986163827258082755124136726682174019723431318993853894714788854473161170631896542152278284490655247715067427440513484578710332274526056525152231423]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 47215195592748931292783718210359208921828045803218004651072462239549388633148595700943167514944684982510338125980851090253184303767189369606648165589592459405350889821565822503724263489473619701522494458298673213036629326760720581383791234165160026039409506980875533109592292749774419132624347342400434451383853687342992514337499964559065209577692804704002377822275184192185242665593653852100142126155067030156023191879519523265101750584679275495018029712668084638211861553152967158421525088829986243671074977143183330408579502909353087762231079239710448235851967724788954135425977755041634325875163216351142911927276444111300554831469637088401071744149609427432448321329037541460223297676141374982364773120683051878689569104919752209155596018487796707385752413045325800859025321325407514224811629893829250324511909254457600152537854314197990143553377183443299619838870092137466944170048847277787169812495594348513099475711811724533624583608758188266540711751368576607185751488075248982678916956713228298643825639397244487473382302695661956982153736693071828006152822222978634249830329606640063041413106751891524409938519660653836047174843274095505075637955360464504340931251248830899512019788416462201643996582065752636344606492458202876726819237531654675397433868925830114890008554513556284031959083926797031631511440793570024614109457799979276877064589834109346056790532711778011497486896539814679194052934115276515653064303507902865201275537327807849947232670385649356111668551038361135432009799808846115802912291850762924961038996513390905680203156649282411753801139169746592462188352142403379948201915092588354001313701957657994727094327939049053653439215898688994977831907951267598871830788192363575346228873922265790069754301386225840420947058567191903770478990224523750984364975124134576387618903492513284901306512382924119462709764577752480127535011494403652331783087739447051462725054621113464561738519374730751084216801147723157685380438004284125255006505203859412172105291866851028144376645604907217658438907949304296848492924779416294472741191173566211363643075549215408724244796335398685582398521804232313803827997464930391826124386685710785905557353697488154001528226195759145228316938925193440025131556331266551904585402012825056631430113319154660613629528312584181110337735514139958941248516365297804203921127094756810639022986568194007878540665212486449369781324092479466091406483509263724160764959541193162035282350278842242693973098552909403657342723905556997482427845580518478050076464958664083705512366105894427129686103058401426142464361953629110772412405460625505756390988463846920873130114591772992979258418305816755960503431685846308900422696063575007852733347948327274798563852898944367164628685412769096250942613639294219835413095169397596095550235447591003638715158725938490)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [294727699442745440975288636500763532094230077489,8774371986013142753701296998387510274167569225214298733699455858548360328415442198744903119656088065184521597772472468,329669314529127012267150881179784618133,68470278517258043941040944229005258546394041135729421902950456868227657834166306534481928782239323600330031457142680166554,673534864514821385488085038173870739324997960052088988,8153971047084771899872649373,69610099752657686901765395577682873032698780225297724674543945822387480478047850105727818369038354946938185427547534237863,570245967464067641975665929737678286845731884810907142708064275034227694990864420418116704928448078003219386387818990356504752,32453915545923369748512685433430194,2414410741088109870142174249199597414487265439228086,8497326629963096545625658639853866336999362820470913656560540261521908871507853364661429102215032430480565796289487033,24309206231140994731761874490338382261711118523,2568159435720315112402477508092933434422865378474108580698077145700210899175540748274475144360565572005741111978997178341032423596192369320134,8497326630238316379544467221247164844435613253366501455260733996370419532234284109792047279183434656853780878676041928,45615393941379113081989432512632950897431632443073745878489076856297682640579828687973612603742625646631658983094144347513159,68944363455813062337321900326643691896944887741756401278255877320900970685632686409500825245714505355993936382540631876003,69610099755663821407715902109381408196589131620338598337146595257309660688190659188415517011496385971657859174711894843817,8416059992164680461098864785967247546013780241913623202912094399470166014128629799170495690278661477762143106073993690,362233777308130038105880238570134938076,313496668127569828955059159882951107330674206809442801120830058677480750429495036021897360138375121656104236501174624961906205466657137121,28272963882778205114637059206242097507114417593229452390200580731978228200,766318296094605451030053127822903878407445277968179698,297767842154857184562405385863562273267,297767842154857184857697454617018769908,297767842154857184562405394659655295477,2967432401262328468134889683972356111704566,37971087504197098042047007650619895,2439314162932590055935668003166453462213112,19784839103082949637531896650885766243830740787784688121,32454083905769155282087841819271674,71879659007115891579734930148449703654895723452060248046929324023598676497361208679700650644641281442905450175243948761595,1060869473003638242843652836691248180521456882234443317813728727424845967974976883080523411139083306063011489358333,36429733349315673290660277498159615]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 480184215647750503377081453523798412027006215019072050453679823594193854303089705391975150315418852069628027237208602591916026884490687606236709115267272028602656949761508684301569778744860829314266880239373796772639374083611925478651701068259034430623785031703819188183490540120868768546352173216546741181460521034968938552100374182062602265915250744325037340776082464193526166280819671040872554527777158268752046868957938166112545782688895040089764715198285538580540027009934675640287961287772501837607730427287987922920708567764190109111219594130552334935272417464892596809437598463785979449591232623045765522106280231211812255692797040991372269850818584313320849277620223000066392405125781811485405186612644048090047726374881457008111434213249246177413236533297897584526011777945519126395022628976581065825755894297129344135790680949569708938379813643390517867481649348251953898861853290418666087149437857030612378073806238055208267841227790736469305519575763537903772237202622214753693566487318316087359115379511809781771486443297635880302814178148601329339953949264287044307171416648457172429085415927683501096015238411133553643865647106660838506725391480359714778731462818247657951292024474839410752579196850748087243839119492420090225555183322946167441462174108619368555736083486306375011072059053024283677215658682791448159099893912555792266393633613604854506113411004873934800809932940925805100028721843481749427284030974689496068908078990201381580988764738996272457446481791180489400532658131197787256202025956629431718243738380346670211322260462579267538311262453631900435268909150158994506452432459047491970111938893925940141523952784292328282346019873915914298988180799503370776308346107806773340091656172977558885488941713657905969324061780937481975579075724625680306089203822779770387729501631817821050917341918512565118378928751653424187770942455227415922195581769389034062873895263750121418336900895272245341294745387629708580312750855728947505567041717542045424302899266808911655301180124567762202180433326490245193693973385437418485794615794887798172737169013491013287565721333507317860576185256471508029097736945770271988226851635062661246551769841468251570637275412044762831667028826809230406803817998539668593913908761702327813066567939542139297773186345963970069963272310110159618026902075268843996203653318942690177595662531405176151255096785876527664376271437140106150511388757906419157965186863506764076192953096053692531485707374939295633950219472166236123739332909107684339423030159027951214953085100229976480568166352368865053821473017236010235866238605548044109258227706185831831780876167169146603610275297155221835496934919375612818607721293910831921410336020883945514597674885138690683826442169932599761086421083281274936994848455365860657358709569014746223030486122059990430084555287864876426012293395790002079694300296786021459864505146230920516331929308)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [93547479535968531620731754838656181510778814210561,362233777476504391001411351854187454978,11419370043260716583817042263760384773702296069,2439312173633945272344174482106995913531911,69691372300930018442830211555849,71657743213678049703419619265305671518811515510746146669586532168941502357211826229469493600230245267679298018112159457802,20743132854905250715463584017430237024883439621822812035041375142511735789398490321443944765710288937639495267559980256043531,2814966616771087183193542832953711172329996,8774371986013142753701296998390494699386645298325425224378158887946540639230425592319382739296027509129577277348225549,71879659006965144498218176950064470014809071537799095720746440095397847159882414723755463674249439502358860009969199194638,8589247504806682855256203791,71657744445441663516639670628780454922882999628744129921022138158442286424760162829525792228019636096611861085015332987408,20825795137602658168098059691315665469075324105125569199951180021547803054951013377709913564446986025131856581422342090105361,69691375925493147428529279967763,38313243082525698008399644209923057177960980,38313243082525767351176026633343068502336021,2532094851959754307276258405123946707791391126893047162439931651149382736482288818210985919859980144793846596058736599574,71879662700903482286530551767303857419493375941578497244735683209536017516112412426126723445562420500985417493816354644503,20991069220410901153706721437717643071371804168015480173371577665291417102602052541079217823652301850034173683975270715990552,21238955110708687380619041906533827350191149443525793848791812622246646413945240794623641620933716957113484451430688777937433,71879657775652450860890701566344466885321140129057243518701231722013678277203609364467632067553619037205246234762074497562,2562386379444304769987145909168613754295168844055922644108010643399322645267369134511290571126504497636924438554186195483,570911791224741243513593725497483805,313497649652642291431682796104027559171481977687030003165720513685063719517333790785735171541680791200138483758454858887025999319216005663,24309206231140994810961018652428933074285666848,2532104702762283827470308295017673797233483437066713858158552760081893262801171592023201609867392013556764416854296994339,14630377822938448789117819875259204533347263012,25077355765007836636427060800615071193452373083850635787752393394541603431841147239708348369698938356232137954261144911057763361783652903,24309206231140994810990037004170356694546489897,1116254448688469282808046657394657829331498,37212227577606943303195205076798220999434796,309096014802713980235609297458215189591910974975772885072665895346967578982400910017978706736476175508340157236486990,24442841900342191246553699988502865692618236815,40242836246230734317731287372571546,20743082420337319330530192300258908841057769119756545839310078442790440842795256624238082386157101933586304212990561957815198,309096014802713982423026924752880468384940313886487168583666871690328226045615205589999105122358930858725150461895637,68470278519663245162905416070519197961683707251516200398139143263746297429170978609756600651831401842323017359875987579873,569884217616448105469982287324258848076597864289178362207711274497419433518446174333588946754375976531705876787436976718809143408590275612329715944975868917,766339490767781230239252063098931107672340998498034687]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 29189981598951097780354794033936259795180257738386613473429576099567618576332346883208185979525011746146151561572284936768891840874058043679667448886246395198558881990957843015598009256752816049421740357133771917792436531675093297375464891796088914230869708170355781757124931130000544575678003808045114528585262539585566702972342811668980021650705230158097100054956378766675834877440221562869803306580816496559131063268510422828918227865255047537550199633765569384875016809443464189742689750523542257931334799361677537321801588359957440326805772998050651139788677388706857392262682736819601165256898215286614026547957823021836000678533686153420307987400150938420015438343372578436097838537995341571365727891989098151622439928075747753985331929925397807199763367154936121886526811079150174727316671052745007384752745960979065959202978659308061467858057291932753495583794323263266223291384219464067071527397426693580926398710564701781880428974120561958352878745495540089508647423310751959180150334694780423989002079116352134701892041925582611876347081254538401043912208211971267417759259199647516630715110607096111543373757232752866877794082265817821382536898094681460301024212498190280174683004205289265790244008511994119549518929027254303950661583804283257516831001841098141283073058671417699035764382110818518510125124084922472641769559990157773053688700907455794396946329957847788460014345490212645233633013051191002814426547857227978762565610905718539589794329073141295225547706897667445279343455262238523100192082763862956611050039909907413578742250656738052545963688483708670952983810312781067502843135907394210924269451474381806491187079329463364633965548210876654895387706147742236897935329253347761948824361536681867964047676808052407757276893072863038052143104739320291319737849025666062947535074199754183804627706823143256562948737626660153744834533631890203050694475066154254854484576126394061235494256211837643716273766490231449853364300621683421105658406779583931958420314686564590585733613247646912762866568524727774721080077838383773619471298028664343041416060685601075143496629938457338179121154293180792865628093114976572986948087917542462513671406315509177664677394978559901374479200907073979877722697524004476107687245894879228061202956616473466388929469898506266106896323461403879718698951651582665129024372741498982745731714141682477940236176786342958949974003616212736624353145529802278450266813262710019108048161370303239855873270153844968300848225580004785807385491767753288294972234484823371851044545818551198340243393639399488982569892903053372905297209510396492225160888562242539592255555849201182105687840467705058662933134120982833778170221163918920270880424081180039908059057941391573248354927313506772372599376737856399719060802217523155461421314074147804633075723194690436546520561268506628351548298836820631633079177903725584839219914399524048174110412841871945546716393194663797710865347455923902589132177039934569447552)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [37731447119471921415479650568629783885731320187472276009846911053096449838783874239422153409568191076511141438691,3644650234838800511252675732710,36348613544293647046386061483713767,10873576073915669069419865026592044323333050623279256045211143480555,297766625527204496294479848002803475696,36429267828239540107684284104713457,297767761579826788330816606235070047474,8497326629963096545625658639853866336999362820470913656560540261521908871507853364661429102215032430480565796289488115,421299992244994196849624447757998090941634343052170109704630805755,46359132370387879768461162607403955450001213541735119846545737828794690215380564900455371367893317495672365719661583372756241,8774371986270019083649963077765526494677746779059216587318052936389220842009933105886138081858973923103440470748013891,588838136294765899270725836888395646287714116345491744575276432862888280293449842476432403891583445596064530186937903127569780,588838136294765899270725836888395646294179804152754555675455560636317633129323705005105299177625737669276977879813488487015836,11943057294215227026071168987480490155665899561602513398778315700651010046882518629159255474615214974297833131911753305125691390882349983039708432799650391551]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1676431420952083341027222422135080221922628553837854204842918141748661935260082757153764720436033938125851281269880140491920579245853240278835893149677403980231275848459813387540337164947865413601237451534223640918832347043031984494406444733873675789619880187181439505206017758462337896533235566413098707986748058159681790461065619070245610539349036701145638479585767296421468474110221945824436844988949271327613363542623059254141214185450515313138705720934422880124430504616694428427529920403486572986488387587062786549900824196283409943879719659999267493001408024700241361231101750771616131865165344554618955881059903186692573545711974376867333631410738131531900354033771748922740867908796699564891224831971883134858750506533469737696519825624151401355938810831885959523174190690402831515594012803713265112275821613684608651200208567699249665589232181057953028907517888190332895902321814220533767244501037597543204153391592699885709045496127578852900179818432739461274537793932646120332613178238061697273997220874024974575454827162027704087739028467036442564159348952115133617814997958092396182310468937842311635539288103744038973300792305006849397563005469541235758931190841480949466242431880639392246390096803092820262258014270343057732134810068179148473076184481216712791042539150408538856930922130793369558586257782366599562960632139212560494264695167246440897279711859481939239080125453939913842702292330910970821230771225689240238105056828991967420841670188753996884130111089952798396705062035868962168261495883879092700179729110578168111339681411555564302620237991048214297854308348016262896317278579627605748352806398718681041217473453455540798675332997382884399860388569840633438788831610782677935250447313915670751024691656303146660329344393695780768054737871082074244358236576754203129069293193907774639227884758901210213821862097725308536381161383154574572116392736600311945039076417451945559051156361557890962422538364690847548377544461604325499811693800929572124411588293588929278818225177197790404655104824131137610863269724550062989597823703873066829964194368377938860210908895141040061735692924883594279234833813943286949048238792462132521755413159659808140574338798242828877255172402607671824804539218375937774876740043104899449820472087229047134429118965515878310934349536417791475598190855173307823889549761037858770542440039313826378639493009532474764184715915425758557848848736867321652981201296397178970842341601799316060947444765584096217544399413650482566425194418673351016720609943369300017743585342752353069898947439430384203904428249919073617332343991679932594010098637349564653948449952934450587116804082607049340021639273414311436638718791845159466567533065429640911060135225539307946953107820081484097069008870755861212993952554043112644916987433228094867497865452965841637333)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [19982861622743777738224992282155772763061626406,8774371986013142753701296998387510274167569225214298733699455858548360328415442198744903099843000889004904206037001833,405139607360227903518152137116380804382350855796997452385563662652792488388362807314191608141351776174821379470894698,419915359683875833222756777153934659559255758023421994886044272679384634052674261293471957986933619540123864967259756,454392115105721002533500937241560321638700529885079260720499029408099640602734320578459440959957920725829664458778222,464242616654819622336570697266596225089970464702695622387486102759161071045608623231313007523679149636031321456354927,25077328036957631248367181531432588132735480235779171501750861721228619993241853528451316098141275584524340933909998866180352407895123574,20742921027254307285207107214070256129187799517171690767172816878567015500449010064431831517836566356304721283343415215498875,109478809488669219427327286965893471781345343704714882217059967,9833251743373016965031367973716341791806109998480261654149,546034762315597302488589320693273721459819681065064681426045162404312555338950031000867505588175517678185654163621118650459824,69610103450203569577107657438681431499723130470081438318855502323514122923322969348483188908359910301994988403002276161201,313496019306615127729656242062664818183109958211917128015828005532287935224893617440545857414188834039987523046324560020111180279777961650,8497326630091532468121102644504072307136279689155521295953964004451213846513521045722384251466953469454732834736547507,4393627411717180653938403872850583856822,11403541431752700731532680969113269903514259195962496289473450812425647432264293141977699291350575351784556087841308704836894067425126072,70296009879530656501843255639444708225707959721558860832742239148890770212788882630739016558461422583133020954767155898052,1050918240397635589228058185174551841744606,70296009878328202699463053026765294160151819163542511367701179374892477806133557836010468615932769120456820771175304111840,575864912907257270516294498968252514631081674442317725646788241958482990161804109528900061528883601470762297107500272820791011,271182389694265044307278292403639559908,20742921027254307285207107214103704263401263791047970372275696927834759095760577878091851189056021980397907878491824318424853,1026900153086397519035459389339287209757495009847033379203818470812604096635719186554264468826446011542357581866791,11403541431752700731532680969113269903514259195962496532447874568405396647522063739338224337493740191808869693162082161584711176724522916,309093609858368445712433887344231775853441299669561421195677602377500591231011144239699241720687554161104952246773729,1661570918144305638843219665721155746086915840157566840067048311955923306737377307938831807994537136258638546422001889001054889166976704525215715,3039016589670109733454604370288566544483053369059304905069915845515753906643067367296646885367302139452209321450485084644509506185191,8497326629963096545625658639853866336999362820470913656560540261521908871507853364661429102215032430480565796289488872,2568455395368911598745830072067121393184874881196571680155052925849183267279206271099557029787351899027050395598288278873557900062999854557169,11403541431752700731532680969113269903514259195962496289540153389200288917919909716047839605043952209090153974749558415669485937639925746,11403541431752700731532680969113269903514259195962496593156277450680339918392189162272671652214945870469029833657506204062797475350685683,1392033866180749601017172969862459705018830468257140697406772149741245849225164351656628705769264981282522190056409968943274167216116,11403541431752700731532680969113269903514259195962496593156277450459430113755248327573190170068953912188229732281219965925470089387288565,11403541431752700731532680969113269903514259195962496289577200524382363636369859548278179276184374287056357383477261041620985266338637814,11403541431752700731532680969113269903514259195962496411031059757046344791424702334105705803289541177356225275630013049829072446483965943,169926009055267285280416622297663538210306453644670490764679715869223803219362398886701011634111894161085834674262102322584856568,70981920003397491595970609169508008254826787822779123328337883040471879737387106073062516105426459194608182734822416951289,8748303088631346775336932271606651428039258782008217870820428633870909339951425978583299616784136526435997550416865274,553554273960586380301667357322179899435836841688154767974850723674870889630540464156009314747796736138711606366003558197864443,65470150287852945540123461789692,7989550346296547512709916669,536331906915403009957790623125841918,368942857983489192410370102214142932175788981642448412423010975440759949708804302510590993703668826942896114975743087878432991231]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 68048691667812022757862662688605311758451334997400450558529033279496942838969952414181139910440802895753853717349069949699245042062783641620876970697249050611506730344296872898202197880142766116653317410959523550741801487708248629367580462187521091987151849150246710847322268173510048071353455191722261268520242637509780517685858864371489574031538047937228138340526551312727553156247679653946679824380544055877092002597584183513341531590488351998081780871567957993056628007865933441417329229465891115517579654950786563812125567625399391399880632930050836738796091901089477923649020080377237936552781015148094601620647545598005476257393179715245032511202487415711545242854195714982259286068771155455708345481059667541640251489660073426428965479406044548335742350372239936244251656433775527440930841074469976203156950360213998723447087595715886690039242243376423098329736527803676153541310036295571154483990673595260309438884232390354591448224268751599924248115082774691264143601182570411622902768001946494974832741970028745053038782514243028998478597633028520229515005532251832984688622748146182279579375468018386017710506145029525719462368108237318561145119134083204507289718120367205026886928329863638719096979372281718863210241709737329488261511820289429824918799194114376862183837133844725715929679392123706003057729130838013538300163652773922353746317655506000692042535839133919311213436315738392228164674821863081692254473722762636406840026594776782413921057740758652148037544371813441063257180557589707065829920487922365828999504511916338298149776166243534716519273118516206461474204573218424883736044835553709179987405185900191354604074212568127287339842256611425960124421056010923396737813994187238899719335775527395760736584282183481676294727323383948057680646872753208868221336445384585089013486439995264180961770355797419268148452561999775724474515506524617601868265771469257024732108458696769688858705636718090052244531012585395484246479664445188493227385256912974212918910802783885430303447869710126232686819536752692038666864294320200290741447256451783717234636512421724657820356936911195807921942320368058038980068527529816009655535705922160174101074613197957445807766106904476806298024456739062114539080774185508641839700099370984244468389935322975057724982903694395461451051360592695936664232622290618807181342941227705993059329205730957905752286124255835271355227563238285226111780801387612815371281641777506555633212823561704142232115514699391202914050358398021019317653218452606886856869615042912994343688016313214900217103600459427831788826059102804157099384355630096712541891438361931390055331252879882629921195554156159893029549661930612166308784243172495220578333152048544063734750977849742059524363017520638096443336419401553370578207978450996019936637128764210511904147435717329604992918470536185469730271355090894587607294775766244669300724036631411429839967879776547601992695578487840223719938250119071674450784216051353576496833267764)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [45036969968687645557906506617937373731897577764312643949289489498084466828038785353263514525971372480131286856836598336694272,69378100740022972744332965320465834902694224986529686412081842659141691080729753193285996459052045970506858562231549929473,45698025937477894156858421925970144771725982447276925168574138293358872619275096699088703736411087764978878068861621694998530,45698025946097834968010429080305068483835346341948601233324963212166060514331707993482888512577844912628616514040905810946053,46276449918789302492093354974833743143685200439542347300199030908031165581663480421079929071712595786870258824562801249462279,368943106131682346899944447663012007361532842549628101809938607422551070819679758200706514314939794608813851999296021529737930761,379096925812300565379845866794395370533297138479959461338150812917965943773069500472581420587293821384072853016000380313291302923,536106215576453703873737663893841932,68034393827317828162669833136011395283300643016299180941562406444686121248984687247319368619458135377185497077420858124301,208782744048216921076484023734344234274611177593083279213542737775632280539265308499932707830171014954202304986320715504572637658997848123409,8664786058560128612771977227976416907511954221739058543701114586857402603852175962969863228543592115477439055837374483,205805612633502115252793993417234967701898662579708024438629753919788382015152830605988629286447439389665421697821449239756879930727042492439,1392033866180749601017172969862459705018830468257140697406772149646877803545996914182351639540546745880256387641282849970931915401240,70981927391724830472157986117662185322558439162040212507853149292613682991270619979556260803211122583025279281685204150299,169926009055267285280416622297663538210306453644670492575035632280335326023408456048925438731603379410947777825347822636545189917,1392033866180749601017172969862459705018830468257140660351493237978008722276066907734406171661037253469815940062175250545688648460318,2592645885283043944779975040131544459844988456455784016958917995486811851489077938527852331093318801423568084270625957919,20742921027254307285207107214070256129187799517171690767172816878969289485865295311538118387596112769640308119106647031392289,35977477116832919538185124702273253060749346,4671454717448589931370315014735617279123401281815156293808648022404617352546707101035487242035166605891966031372346671674551281699,37397938760310606093278930932344210655922766321128303536949122700759829164097759888595512780079376295760797905620348641182341268613157,313496024868202528288739127007073887088375253315560981431385469222455292996050981482903471296272181180167404038918500726474753660130797606,45615393941379113081989432512466044310214720020744187036439453155222113666439439558822032360817678205145872074113390833936424,1392033866180749601017172969862459705018830468257140660351493237978015305298583430363136005308026323480193687688138856327477689690153,1392033866180749601017172969862459705018830468257140660336114601126177666477469194943210154220225397982362234804550309555536354453546,46359132370387879768461162607403935077154651756222380963285076470379812317445936452975421046249844071414929162428546916919341,25077328036957631248367181531432588132188567405745682515563686355675319245249947563456117680718460238992336552427006507778565063462463534,766338759124845633923647916447624402382787955503671350,24759336089662354293250990197254603823668849926722510478593212733752380423704888223780362449814284616817816520471508806722912098160060471,1392043343823048262086440849851081041203092885407676009008351273089369612777777531558714258648843430494518758397137973835962249226318,4671454717458668225466756118547386107090921779052368161433203692836546966108663595803214479015886988173353707909999592075778173008,69610107143991160283903279057535585264320782959599687516661861509451463942074173094909261709281049360074955721574682044501,11374746790744855695925544814068252799131461718,28796494830869789461748875093849916334008274442570956258620856445801103844463583988794914971626878213514534282907720997678105674266239881925007705428532356605651044,13437687242533721318403664177738853269229781949537259989095,313497377931013341948997558084577220880237862107786552719301241262694292807057029113567659366512237415440769862041481710196052306880997499,570245937199631442106633355553259983293389756750587626631101491411928041275932455236790440198475951513065152464097009440237692,2432104332041431250,69617927210908194074369492397196082625952649701549177787926622275230196974653415441020654599454807577641943525758922238178,169926009055267285280416622297663538210306453644670492575035403104333207935259052120237934889442734681296845844694592650358139118,69610107143990903407573330391456207248100272782045842598808242912373623087772362008739803590887014386922986560077594470643,20742921027254307285207107214137079065313194290334224236879784870943716818040674381939876608228936732975374374707126008391944,570245937188547523422910050276982735921422262782543863864621895225357234611992180216205420602281512990039634611311723428292927,3022497001971136622354496835829870608715662722838007624965108410208533729635450689155183586196602524534147734068418917139017541724480,570245937188547523422910050276982735921422262782543862760288546677478825558886237050182494913040946866728939493903132988123489,8497326629944744071739959997683375489600602308468838561815444420555753408078198547201041379585020714920162296147847524,2444738078742916345895621290705555471313258,4671454717448581311880479131869042672825285511484337769494822827736733088170956654816162845328599816632556613882813143494286223816,20027463153023115217341243148406747846294743499,3564897100000752039220550111687951122339611631968384294967480875782304736949100376072499979744434107346336182104425881303893504441655126506872594830551602768903225991300225702144485,21038361724779615293591139074448801713629454048863243496643685775786576018865475986874976999071417250029572205801031222068604406536010629814266367]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 129933765214217845659763732075390614824850790377192043811131009640001159432040450192512544434496590754124914580714799606226749674365723518382897170481201512422710763300557395592074069825540082167200738171916943926526907959009727079868033935650890018769430644096513155736454650037609842592974455981837482213439156734908102464337005473797684221822169516007838040532112502328002722068738935060632542832351874179386205402349794937354167253582714649547915498339292986225822983405978908936383576014585339789653753774135759255356985209288852059240206829455151105054209853987759576899664994365176267566362486410876547835422869344251933237023966848209119206998189018291108755090683342229193342004215794562834521129252317717002837498911543837248346666658694815774872285504923062908118957203163240334613422198022235396759141113449977841149506523289417691807712388947185359573178521912203184967043467397491099187708532197127375307259841767457296760918645956780252386388330994265930035567035424264237082426426513438277381255427637871737712030642815341106120599957176799845878298151302342038913614154205241557998346195312261990283007883543083904786134320035343835152877829474896679159819100272428529228758506880803259918199491499725816989283463153982562498681134184342761852095935323812763209991787205117592578146233550559664471945031275304333529580500544929355334745243860846082310612175059772569587253782787665548957040908779172583774334008565794168856734473178913155528995473357986589569938644320923728333228531283891554483096344472074248630144400205925082184107764426149371235761429889425755152459684153498688156656523436227247810126869248708991034504958210213021574134635838562654028249219856032726516921784706665359379346874222704463587752499712111264549624314614295336144857724830843033040351725972428437341309758348815282638011368922708635531388820884680978027609328952346950315971699122424700496902770096290449512372147886998333469504830197974664677187267497429882024011976956670619505735191942152203014414961171167812384533899515510392252210873089883392961321657252674178962041380587987351513317751831484314870725942153672560810730018203562698942248697327303177702663513278018711745230484103687207974802005619419142472173035768499532027216278420686059957828709049445391184117495102979267597377585518473821981036430933397643897791035434159824837927066620170907194000311525288763092500384029933341003479726353985799226296262259888070489765699741366761336332934171292865361372151154729868611891851910670004983175383780976757027405403639138933963661543949897361741496644109905712871686334077519767884751858970622295875708596503207419432582613865021409429973684980810053504150586992943801118462929189780260155250060457801127177926986926837965038699615155661133684291374933587118911654233441004233107094507754959180195007237023957025501842181449585018625931335568126129277455832857854296752621074648623002027879137913380841046249285997931027072485454698402368850028375800584589712621618065046905914320611178295193251695716800237337739597670306627700551674)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [316485093418340325290524296891057673320921442438450197382680223184579620665593175961088551133868441344630453795138525,8136552010709007121452530036766435525697840945773639315762042859067132707239331101972634664842051317069346915443911665,2308629121443410080613948034007610854484979,205805839875981152448777171173116148993746879337996827014559272901886711730549296755673209644831639639889714559890611557170930987085110291449,2439314165528827620513425747496711244229626,8416059992164680458364634477476829286127625346223503578062801065403500796055889439747354616087641187396318932750150652,44866482792041931979537328270224381,4565703445800262724647241499780066859851223349828598619280263133796863505163896635016875924843129674144120571483289079849941052415]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 448820168508845173840779505145634820198190026079644919348580057700561163988491708599438479309926211196445114557158471627126168160267313355635731003200233977244104854976389039593757206475306446488507452619405921751955300510277049846022470986895730992524259981039198963554669292160752727631203918586451404575226943241373420774476023446320353095576325422539044443903592690487349594438107988489623502166257563093434874389587994997122109894900108298728945815958942746757582142423598240366058539656705699934598712585718003109604450545904649176770465464366515017599057054749917578277751374401992140123148932518754733811282120911273247914523239038689259705487042506734391541649011100464290726960936787736022934472806411622440071247764832478850540678694909502434411081971484924656206809993906517000456791295226419658878362005517596043132616743328630584645073255347028287788874200544889357644590311911923211563376441069947795068849144229213089253608307374303418457895212501241134465854307756085755016443091975864434513738514653632640004629881987387620703294867764490420210559947379803897218653051378598397876519084257289480581338245378896455351882269290837063638952458199690002146724695625539499050278956427535932254785309926189058345435422898527608598637674323424409909040240517818426671210224257120327680179022374190822634171857638488688534431922311071767714218165803110504904251186085031978740287806358691690571335956041894539778233751808637721368502062512409027769739945903471306484136553745347682074824020304029615292134161321733190975950619331949222639042379773133988558786110241000618322514558067027517758170554735538686444712499016257363253669694946742325930295988149839967187081980727185322198467868050160681291890292354689577116975127406359392947900121706056682835275070458108653358823147147480511214637282979960078410038378997809136737883688033293123191275827752791740250056460390013872185472130536697110118593936773819047836695945857123904848602059134749719780120650725765615949002429479279205657824730528859830611687108227941967596826753127895886309063781378634394695963355282382550534081774574584765720627617955055727496090173086453204893731592896039845003132259848846098650048768247089136008256462943737204809847898788601904153824672261494357217620482830589419826724272711590255121278657226417056852844791977023923735428066866545473666312627387717181771222133885887112645399154137071196133959999801995769377124170108710398212247142666375204468989016918879190146892408683243425133880421645203344256021036271094211770641213626070775923681495403013960720244374715367331452454098615169267499361642025086051704067682639102991857213345177206547965592140180614275180022718115270361406879648019282271783010225804219600801131362508093776800300143396065956278495332760607200870107289185480965803751662212498786942485670352255903820425529156213452)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [37731153547164116908256086779274948874786422524578830720271090391161425157110715588683208316237242778235445554464]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 289 s14 11264 (Replay.Compact.unpack 289 11264 1428040889721750638615174920862293979492802572051642644125005236416579752509930333486993656680096391791947706205211942507503647638758620827071743564239486715278633323224483707634165742212901550268148775012330203852780790274677338335089444448211278556545499534615186200170840903154318231557203531099452564416440291056353655378558912810375694932725807355669439912950211589793320457428759383467827408261701753403095610072585202349493139520899714438560212273587051805200861271870079302766300886384778698934489309968472018990732753251026014887481620678307593671442534985520803212703258447071071789334060096974696838532586986324960742465063036442770689386275925544829738245026819598258121822460272011832410554086772156730702374615837320346629263260314546455722544827501162211122333010397480032354756597772552475051779810552921494030323319469808257154161839645467482155662543081443011541443803289030940390227249431323023287100780455946383006816280911643685561049058729886530069578677268218795386044965905214839435614243348764292843371013077860667047408870754217057724426202443958316504215987291825657363130483127465227529422958048838971467267375663732153133733058409330070476019111604662812094116370222758700498416259070402565937978753290665670546988073998505049875806048521205522486778582042837698161668019021474898066614621735227052054942317038298508362052301103322459845224973454581497932194032833718537626764851203904314051421755657772149246345503786887962049987619704114292478071103034595823521849600821036154124141179346810884527260312012197991060112360659579683346685058082631670951291324466740692036899144080834897255624577677690785232148754416818492948397790080798244)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503058265650820005732209404426352483110734318216197756833009705328575048 := by
  have h := step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))) 11552
  rw [show get s15 11552 = 3618503058265650820005732209404426352483110734318216197756833009705328575048 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503058265650820005732209404426352483110734318216197756833009705328575048)
    (b1 : f 1 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b28 : f 28 = true)
    (b29 : f 29 = false)
    (b32 : f 32 = false)
    (b36 : f 36 = true)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b67 : f 67 = true)
    (b73 : f 73 = false)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b96 : f 96 = true)
    (b100 : f 100 = false)
    (b102 : f 102 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503058265650820005732209404426352483110734318216197756833009705328575048 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503058265650820005732209404426352483110734318216197756833009705328575048 : Nat).testBit z.val → z.val=3 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=53 ∨ z.val=57 ∨ z.val=58 ∨ z.val=64 ∨ z.val=73 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=135 ∨ z.val=146 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=181 ∨ z.val=193 ∨ z.val=200 ∨ z.val=205 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b3,b4,b12,b13,b20,b22,b26,b28,b29,b32,b36,b49,b51,b61,b65,b67,b73,b76,b77,b86,b90,b96,b100,b102,b112,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have b20 : plus l z d 20 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j12.mp (eq.mp a))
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
  have b28 : plus l z d 28 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 28 = true ↔ (∃ i,(z i).2.val=27 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 27 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j10.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => j11.mp (eq.mp a))
  have b36 : plus l z d 36 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 36 = true ↔ (∃ i,(z i).2.val=35 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j15.mpr trivial)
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
  have b96 : plus l z d 96 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 96 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j13.mpr trivial)
  have b100 : plus l z d 100 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 100 = true ↔ (∃ i,(z i).2.val=35 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j14.mp (eq.mp a))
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
  exact block27 (plus l z d) result b1 b3 b4 b12 b13 b20 b22 b26 b28 b29 b32 b36 b49 b51 b61 b65 b67 b73 b76 b77 b86 b90 b96 b100 b102 b112 b113 b125
