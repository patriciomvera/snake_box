import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 136904298930329)) (leaf 45501833335)) (.fork (.fork (leaf 4522465) (leaf 1193447346517305449837751713954)) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 4309361) (leaf 713101823203226734181224742928)) (leaf 463241732871)) (.fork (leaf 56367819) (leaf 106114751783085)))) (.fork (.fork (.fork (.fork (leaf 7129) (leaf 140200551768223)) (leaf 441898509007)) (.fork (leaf 54516201) (leaf 95115071037483))) (.fork (.fork (.fork (leaf 4440461) (leaf 990414902064898750246649135120)) (leaf 18143082831881)) (.fork (leaf 58186665) (leaf 123710025212113))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel))⟩,(incC true 7 14 3 (by decide +kernel))⟩,⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 601) (leaf 138004481400955)) (leaf 51407077454)) (.fork (leaf 5021748) (leaf 69826975162455))) (.fork (.fork (.fork (leaf 4407775) (leaf 841863304062557166928214392852)) (leaf 472101184289)) (.fork (leaf 57236277) (leaf 119311441764505)))) (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 141303956119745)) (leaf 455456154355)) (.fork (leaf 55614063) (leaf 99517413531813))) (.fork (.fork (.fork (leaf 4473315) (leaf 1119161876109595754168954421316)) (leaf 56630151028807)) (.fork (leaf 39729766433) (leaf 132505178546321))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 38 (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 25 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 27 55 8 (by decide +kernel))⟩,⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 137997233135739)) (leaf 48453926946)) (.fork (.fork (leaf 4555201) (leaf 1228113899115955198964373520496)) (leaf 68726792233005))) (.fork (.fork (.fork (leaf 4366867) (leaf 817101480593356630685620125706)) (leaf 467537224469)) (.fork (leaf 56875785) (leaf 113812943986823)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 140204578398331)) (leaf 451026428647)) (.fork (leaf 55040553) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 4456857) (leaf 1049843277800734667185862017064)) (leaf 44535120453641)) (.fork (leaf 58384717) (leaf 129207986053219))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(incC true 24 49 7 (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 13 26 5 (by decide +kernel))⟩,⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 4] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 139103322218709)) (leaf 53823291506)) (.fork (leaf 53762445) (leaf 83022725570691))) (.fork (.fork (.fork (leaf 4424129) (leaf 911196409186092210184164016176)) (leaf 475322802985)) (.fork (leaf 57645927) (leaf 123709085573265)))) (.fork (.fork (.fork (.fork (leaf 4276553) (leaf 141304224768237)) (leaf 458677773053)) (.fork (leaf 56007327) (leaf 102814874558491))) (.fork (.fork (.fork (leaf 4489713) (leaf 1168690358751333830316596461656)) (leaf 62129454243913)) (.fork (leaf 42951385169) (leaf 133606032564323))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(incC true 18 37 7 (by decide +kernel))⟩,⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 136905641205941)) (leaf 47245819920)) (.fork (.fork (leaf 4538779) (leaf 1228109365533442170262822191216)) (leaf 67626072694811))) (.fork (.fork (.fork (leaf 4342049) (leaf 747749031476021552104815771662)) (leaf 464852542219)) (.fork (leaf 56548065) (leaf 106115691372719)))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 140202833862815)) (leaf 443643552467)) (.fork (leaf 54843921) (leaf 96214716899371))) (.fork (.fork (.fork (leaf 4440533) (leaf 1010224360840251973481320742936)) (leaf 37933755179011)) (.fork (leaf 58384681) (leaf 124802288115811))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel))⟩,(incC true 22 44 9 (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,(incC true 8 16 5 (by decide +kernel))⟩,⟨(monoC true 12 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 138005018534011)) (leaf 52615184480)) (.fork (leaf 53188935) (leaf 72020360470531))) (.fork (.fork (.fork (leaf 4407803) (leaf 886434585716887172541300916262)) (leaf 473711993635)) (.fork (leaf 57416523) (leaf 120409073868827)))) (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 141304224686273)) (leaf 457066963705)) (.fork (leaf 55827081) (leaf 101716972740661))) (.fork (.fork (.fork (leaf 4489627) (leaf 1129071441495734758279360872520)) (leaf 61029808201775)) (.fork (leaf 42280214599) (leaf 132506789388457))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 47 (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩,(incC true 28 56 9 (by decide +kernel))⟩,⟨(monoC true 26 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(monoC true 17 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 34 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 577) (leaf 138001528610971)) (leaf 50467438656)) (.fork (.fork (leaf 4563499) (leaf 1252872095844639916863203786938)) (leaf 69823216672815))) (.fork (.fork (.fork (leaf 4407727) (leaf 827006209981051255601953849414)) (leaf 470624609051)) (.fork (leaf 57056031) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 140204713140347)) (leaf 452637237995)) (.fork (leaf 55253571) (leaf 99509627953203))) (.fork (.fork (.fork (leaf 4473241) (leaf 1084492905179650891422031331382)) (leaf 48934106603593)) (.fork (leaf 58399683) (leaf 130307766132963))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(incC true 26 52 8 (by decide +kernel))⟩,⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,(incC true 14 28 6 (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 139105066770555)) (leaf 435857973953)) (.fork (leaf 54319569) (leaf 87421443301511))) (.fork (.fork (.fork (leaf 4424169) (leaf 950815326183454880137596371008)) (leaf 478275953455)) (.fork (leaf 57842559) (leaf 123709890928797)))) (.fork (.fork (.fork (.fork (leaf 4292941) (leaf 653673446877058986333161201670)) (leaf 461496689413)) (.fork (leaf 56187573) (leaf 105015105871919))) (.fork (.fork (.fork (leaf 4506065) (leaf 1188490447982663666200514658400)) (leaf 66524279119913)) (.fork (leaf 43891023967) (leaf 134705544077493))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 48, 32, 128] (by decide)) (by decide +kernel))⟩,(incC true 31 62 10 (by decide +kernel))⟩,⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,(incC true 20 41 6 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 46 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 136904835899593)) (leaf 46173003905)) (.fork (.fork (leaf 4538769) (leaf 1208304440598833875861399470184)) (leaf 66528440279127))) (.fork (.fork (.fork (leaf 4325755) (leaf 732911281978543932467369525284)) (leaf 464584073995)) (.fork (leaf 56515293) (leaf 106115557138605)))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 140202699514015)) (leaf 443375084243)) (.fork (leaf 54680061) (leaf 95119231787051))) (.fork (.fork (.fork (leaf 4440501) (leaf 1010224359954776731096469012504)) (leaf 31339772813353)) (.fork (leaf 58219437) (leaf 124801482793059))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel))⟩,(incC true 22 44 7 (by decide +kernel))⟩,⟨(monoC true 21 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(incC true 8 16 3 (by decide +kernel))⟩,⟨(monoC true 11 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 138004616012003)) (leaf 51944013910)) (.fork (leaf 5218508) (leaf 72018749857795))) (.fork (.fork (.fork (leaf 4407791) (leaf 846815668756404478836625424406)) (leaf 472369652513)) (.fork (leaf 57269049) (leaf 120407060602907)))) (.fork (.fork (.fork (.fork (leaf 4260129) (leaf 141303956250849)) (leaf 455724622579)) (.fork (leaf 55794309) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 4473337) (leaf 1129066605497276867736515969096)) (leaf 56630687948871)) (.fork (leaf 40266702889) (leaf 132506252353737))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 37 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩,⟨(monoC true 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 16 32 7 (by decide +kernel))⟩,⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 138001260109979)) (leaf 49796268086)) (.fork (.fork (leaf 4555257) (leaf 1247920940039696207939779362936)) (leaf 68727329169461))) (.fork (.fork (.fork (leaf 4407707) (leaf 822053845287203942044074016780)) (leaf 467805692693)) (.fork (leaf 56908557) (leaf 117110136316053)))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 140204578791547)) (leaf 452368769771)) (.fork (leaf 55220799) (leaf 97318524526737))) (.fork (.fork (.fork (leaf 4456897) (leaf 1064700371882249584611865968782)) (leaf 44535523156043)) (.fork (leaf 58384743) (leaf 130303738880045))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(endC h 50 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 139104664461493)) (leaf 54494462076)) (.fork (leaf 53942691) (leaf 85218258296859))) (.fork (.fork (.fork (leaf 4424161) (leaf 945862961526514563876414799934)) (leaf 476799378221)) (.fork (leaf 57809787) (leaf 123709622493337)))) (.fork (.fork (.fork (.fork (leaf 4276565) (leaf 141304358904001)) (leaf 460154348287)) (.fork (leaf 56154801) (leaf 103915996749877))) (.fork (.fork (.fork (leaf 4506001) (leaf 1178595087880760525202285363292)) (leaf 62129856897071)) (.fork (leaf 43219853397) (leaf 134702322065461))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(monoC true 28 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel))⟩,(incC true 19 38 7 (by decide +kernel))⟩,⟨(monoC true 19 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 137997098901595)) (leaf 48051224604)) (.fork (.fork (leaf 4538849) (leaf 1228113899115955198962762645616)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 4358445) (leaf 767577834835439091427274178582)) (leaf 466194883345)) (.fork (leaf 56711925) (leaf 109411541508227)))) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 140203907735727)) (leaf 445120127705)) (.fork (leaf 54876693) (leaf 96217938911367))) (.fork (.fork (.fork (leaf 4440549) (leaf 1025081454921766890906921844766)) (leaf 40134925950981)) (.fork (leaf 58384687) (leaf 127008827564131))))) :=
  ⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 13 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 23 47 8 (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩,(incC true 9 19 5 (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(endC h 22 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 643) (leaf 138005287166179)) (leaf 53286355050)) (.fork (leaf 53582199) (leaf 76425118900227))) (.fork (.fork (.fork (leaf 4424089) (leaf 911196409186092210183895384112)) (leaf 473980461859)) (.fork (leaf 57465681) (leaf 122610110881991)))) (.fork (.fork (.fork (.fork (leaf 4276489) (leaf 141304224751809)) (leaf 457335431929)) (.fork (leaf 55974555) (leaf 101716973658265))) (.fork (.fork (.fork (leaf 4489665) (leaf 1153833264669805403740172337234)) (leaf 62127843434573)) (.fork (leaf 42548682827) (leaf 132507057823917))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,(incC true 17 35 8 (by decide +kernel))⟩,⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 138003542139035)) (leaf 51004375112)) (.fork (leaf 5014110) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 4407751) (leaf 841863303177095435342177665044)) (leaf 470893077275)) (.fork (leaf 57088803) (leaf 119311307448473)))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 141302345490649)) (leaf 454113813233)) (.fork (leaf 55417431) (leaf 99516339658901))) (.fork (.fork (.fork (leaf 4473289) (leaf 1109252612881106658073752371264)) (leaf 56628003282983)) (.fork (leaf 38655893521) (leaf 131404458745903))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (missingC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 26 52 10 (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel))⟩,(incC true 15 31 6 (by decide +kernel))⟩,⟨(monoC true 15 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 681) (leaf 139105067163771)) (leaf 437468783299)) (.fork (leaf 54483429) (leaf 89619258433539))) (.fork (.fork (.fork (leaf 4424185) (leaf 980510172086854270676569718796)) (leaf 7147429601283)) (.fork (leaf 58022805) (leaf 123710025162911)))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 688339999733882083300511727622)) (leaf 461765157637)) (.fork (leaf 56335047) (leaf 105015240155183))) (.fork (.fork (.fork (leaf 4522393) (leaf 1188499817268455151218130681952)) (leaf 66527500754985)) (.fork (leaf 44964896879) (leaf 136903761928345))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 4 8 3 (by decide +kernel))⟩,⟨(monoC true 10 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 95, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 136904835899561)) (leaf 45636067449)) (.fork (.fork (leaf 4530727) (leaf 1198399711211152762293703704676)) (leaf 66528305913909))) (.fork (.fork (.fork (leaf 4325665) (leaf 713101823203226734181224775704)) (leaf 464449839883)) (.fork (leaf 56498907) (leaf 106115288703129)))) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 140200686117039)) (leaf 442032743119)) (.fork (leaf 54663675) (leaf 95118829920301))) (.fork (.fork (.fork (leaf 4440493) (leaf 1010214688548219814063071363096)) (leaf 22541129293829)) (.fork (leaf 58203051) (leaf 123710025212121))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bothC h 59 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(incC true 22 44 6 (by decide +kernel))⟩,⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,(incC true 7 14 4 (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 138004481663099)) (leaf 51809779796)) (.fork (leaf 5021876) (leaf 69827109511271))) (.fork (.fork (.fork (leaf 4407779) (leaf 846815668756377456688769843222)) (leaf 472235418401)) (.fork (leaf 57252663) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 4260119) (leaf 141303956250817)) (leaf 455590388467)) (.fork (leaf 55777923) (leaf 99517816021045))) (.fork (.fork (.fork (leaf 4473321) (leaf 1124119076801887445821395845190)) (leaf 56630687899719)) (.fork (leaf 40132468775) (leaf 132506252353681))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 41 (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 25 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(incC true 27 55 9 (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 138001260044443)) (leaf 48856629288)) (.fork (.fork (leaf 4555249) (leaf 1242968575382764907675556429942)) (leaf 68727060930605))) (.fork (.fork (.fork (leaf 4407687) (leaf 822053844696854088489839919116)) (leaf 467671458581)) (.fork (leaf 56892171) (leaf 114912858284177)))) (.fork (.fork (.fork (.fork (leaf 4227361) (leaf 140204578660475)) (leaf 451160662759)) (.fork (leaf 55056939) (leaf 97318524477487))) (.fork (.fork (.fork (leaf 4456873) (leaf 1059748007188411278803332268172)) (leaf 44535523156041)) (.fork (leaf 58384725) (leaf 130303738617901))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 19 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(incC true 24 49 8 (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 13 26 6 (by decide +kernel))⟩,⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 655) (leaf 139104127590573)) (leaf 54225993848)) (.fork (leaf 53926305) (leaf 84122371432583))) (.fork (.fork (.fork (leaf 4424133) (leaf 935920755438411884356153589818)) (leaf 475457037097)) (.fork (leaf 57662313) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 4276563) (leaf 141304358772929)) (leaf 458812007165)) (.fork (leaf 56138415) (leaf 102815008776219))) (.fork (.fork (.fork (leaf 4497955) (leaf 1178586625400023222798062420060)) (leaf 62129722466349)) (.fork (leaf 43085619283) (leaf 133606435217507))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 59 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,(incC true 29 59 11 (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,(incC true 18 37 8 (by decide +kernel))⟩,⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 136905775308983)) (leaf 47380054034)) (.fork (.fork (leaf 4538825) (leaf 1228113899115946189564484649072)) (leaf 67626206978075))) (.fork (.fork (.fork (leaf 4342093) (leaf 767577834835439090877182820374)) (leaf 466060649233)) (.fork (leaf 56695539) (leaf 107211444477955)))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 140202833862871)) (leaf 444985893593)) (.fork (leaf 54860307) (leaf 96216999387271))) (.fork (.fork (.fork (leaf 4440541) (leaf 1015176725534081272640691126410)) (leaf 40133315338245)) (.fork (leaf 58384685) (leaf 125906229502117))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel))⟩,(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 23 47 7 (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel))⟩,(incC true 9 19 4 (by decide +kernel))⟩,⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 138005152948451)) (leaf 52883652708)) (.fork (leaf 53565813) (leaf 72022507954179))) (.fork (.fork (.fork (leaf 4424081) (leaf 911196408632676376074215096368)) (leaf 473846227747)) (.fork (leaf 57449295) (leaf 122609573945543)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 141304224686305)) (leaf 457201197817)) (.fork (leaf 55958169) (leaf 101716973494325))) (.fork (.fork (.fork (leaf 4489631) (leaf 1148880900271092483464258715728)) (leaf 62127843418185)) (.fork (leaf 42414448713) (leaf 132506789388489))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 17 35 7 (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 138003407790235)) (leaf 50601672770)) (.fork (.fork (leaf 4972718) (leaf 1257824460501553204927940493436)) (leaf 69825364418639))) (.fork (.fork (.fork (leaf 4407735) (leaf 836910939368709852820780105746)) (leaf 470758843163)) (.fork (leaf 57072417) (leaf 119307280507029)))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 141302345441489)) (leaf 453979579121)) (.fork (leaf 55401045) (leaf 99513654517813))) (.fork (.fork (.fork (leaf 4473257) (leaf 1084509830362490931463398277174)) (leaf 51129505521691)) (.fork (leaf 38118957065) (leaf 131403384971311))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 128] (by decide)) (by decide +kernel))⟩,(incC true 15 31 5 (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 139105067032699)) (leaf 437334549187)) (.fork (leaf 54335955) (leaf 87421711769627))) (.fork (.fork (.fork (leaf 4424177) (leaf 965653078595662189055595044870)) (leaf 478410187567)) (.fork (leaf 58006419) (leaf 123710025097375)))) (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 688339998553290462583100424198)) (leaf 461630923525)) (.fork (leaf 56318661) (leaf 105015105904687))) (.fork (.fork (.fork (leaf 4506097) (leaf 1188499817268446144018875940960)) (leaf 66524279136309)) (.fork (leaf 44562194537) (leaf 136901614280857))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 4 8 2 (by decide +kernel))⟩,⟨(monoC true 9 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,(incC true 31 62 11 (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel))⟩,(incC true 20 41 7 (by decide +kernel))⟩,⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 136905372803301)) (leaf 46843117578)) (.fork (.fork (leaf 4538777) (leaf 1223161534459014884902752075886)) (leaf 67626072629275))) (.fork (.fork (.fork (leaf 4334095) (leaf 742796666782183246296282071052)) (leaf 464718308107)) (.fork (leaf 56531679) (leaf 106115691307167)))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 140202699579551)) (leaf 443509318355)) (.fork (leaf 54696447) (leaf 96210421899303))) (.fork (.fork (.fork (leaf 4440517) (leaf 1010224360840251973481186525208)) (leaf 33538661785629)) (.fork (leaf 58383297) (leaf 124801751244899))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 633) (leaf 138005018271867)) (leaf 52212482138)) (.fork (leaf 53002939) (leaf 72019286728707))) (.fork (.fork (.fork (leaf 4407799) (leaf 846815668756404478836625522758)) (leaf 473577759523)) (.fork (leaf 57285435) (leaf 120407194820635)))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 141304224555201)) (leaf 455858856691)) (.fork (leaf 55810695) (leaf 100617059360903))) (.fork (.fork (.fork (leaf 4489617) (leaf 1129071441495703231432567619656)) (leaf 57731273482311)) (.fork (leaf 41743278143) (leaf 132506252353743))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 44 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(incC true 28 56 8 (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,(incC true 16 32 8 (by decide +kernel))⟩,⟨(monoC true 17 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 138001394393243)) (leaf 50064736314)) (.fork (.fork (leaf 4555259) (leaf 1247920940039705221736103870584)) (leaf 68727597867061))) (.fork (.fork (.fork (leaf 4407711) (leaf 822053845287203943693542785036)) (leaf 470490374939)) (.fork (leaf 56924943) (leaf 118207768879239)))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 140204578857083)) (leaf 452503003883)) (.fork (leaf 55237185) (leaf 97318524526761))) (.fork (.fork (.fork (leaf 4465183) (leaf 1079557465668652625655670014100)) (leaf 48933703852041)) (.fork (leaf 58384767) (leaf 130307497681093))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(incC true 26 52 7 (by decide +kernel))⟩,⟨(monoC true 23 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 14 28 5 (by decide +kernel))⟩,⟨(monoC true 14 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩,⟨(endC h 62 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 139105066262651)) (leaf 54628696190)) (.fork (leaf 54303183) (leaf 86322064891931))) (.fork (.fork (.fork (leaf 4424165) (leaf 950815326183445870738781503552)) (leaf 476933612333)) (.fork (leaf 57826173) (leaf 123709622509721)))) (.fork (.fork (.fork (.fork (leaf 4292897) (leaf 141304358904033)) (leaf 460288582399)) (.fork (leaf 56171187) (leaf 105015105675311))) (.fork (.fork (.fork (leaf 4506025) (leaf 1183547452611514839356069757022)) (leaf 65427989127267)) (.fork (leaf 43488321625) (leaf 134702322327605))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩,(incC true 30 61 11 (by decide +kernel))⟩,⟨(monoC true 28 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 137997233119323)) (leaf 48185458718)) (.fork (.fork (leaf 4555177) (leaf 1228113899115955198964373258352)) (leaf 68723570810925))) (.fork (.fork (.fork (leaf 4358529) (leaf 812149115899509319876720771140)) (leaf 466329117457)) (.fork (leaf 56728311) (leaf 110511187370119)))) (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 140204577906811)) (leaf 450892194535)) (.fork (leaf 55024167) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 4440573) (leaf 1049828770395719859609753681960)) (leaf 44532435656713)) (.fork (leaf 58384695) (leaf 128108474425541))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,(incC true 23 47 9 (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 13 26 4 (by decide +kernel))⟩,⟨(monoC true 13 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel))⟩,⟨(endC h 26 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 139100905971885)) (leaf 53689057392)) (.fork (leaf 53746059) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4424105) (leaf 911196409186092210184163819568)) (leaf 475188568873)) (.fork (leaf 57629541) (leaf 123709085524113)))) (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 141304224751841)) (leaf 458543538941)) (.fork (leaf 55990941) (leaf 101717107974297))) (.fork (.fork (.fork (leaf 4489697) (leaf 1158785629363652716749034520660)) (leaf 62129454243881)) (.fork (leaf 42686259806) (leaf 132507191861423))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 29 59 9 (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel))⟩,(incC true 18 37 6 (by decide +kernel))⟩,⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 138003676356763)) (leaf 51272843340)) (.fork (leaf 5014111) (leaf 69826975162423))) (.fork (.fork (.fork (leaf 4407763) (leaf 841863304062557165278745624596)) (leaf 471966950177)) (.fork (leaf 57105189) (leaf 119311441666201)))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 141303419248833)) (leaf 454248047345)) (.fork (leaf 55433817) (leaf 99516876496949))) (.fork (.fork (.fork (leaf 4473305) (leaf 1109271653573446052925511303232)) (leaf 56628540203047)) (.fork (leaf 39058595863) (leaf 132503030849709))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 27 55 7 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(monoC true 15 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 689) (leaf 139105067229307)) (leaf 440421933773)) (.fork (leaf 54499815) (leaf 91819355463811))) (.fork (.fork (.fork (leaf 4432411) (leaf 990405230067978467210733617168)) (leaf 11545476112387)) (.fork (leaf 58039191) (leaf 123710025179345)))) (.fork (.fork (.fork (.fork (leaf 4309323) (leaf 698225385127853240133640929290)) (leaf 463107498759)) (.fork (leaf 56351433) (leaf 105015642808479))) (.fork (.fork (.fork (leaf 4522433) (leaf 1188499817268455153417690808416)) (leaf 66527500755017)) (.fork (leaf 45099130993) (leaf 136903762026649))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 6 13 3 (by decide +kernel))⟩,⟨(monoC true 10 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,(incC true 21 42 7 (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 136904298930329)) (leaf 45501833335)) (.fork (.fork (leaf 4522465) (leaf 1193447346517305449837751713954)) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 4309361) (leaf 713101823203226734181224742928)) (leaf 463241732871)) (.fork (leaf 56367819) (leaf 106114751783085)))) (.fork (.fork (.fork (.fork (leaf 7129) (leaf 140200551768223)) (leaf 441898509007)) (.fork (leaf 54516201) (leaf 95115071037483))) (.fork (.fork (.fork (leaf 4440461) (leaf 990414902064898750246649135120)) (leaf 18143082831881)) (.fork (leaf 58186665) (leaf 123710025212113))))) (.fork (.fork (.fork (.fork (.fork (leaf 601) (leaf 138004481400955)) (leaf 51407077454)) (.fork (leaf 5021748) (leaf 69826975162455))) (.fork (.fork (.fork (leaf 4407775) (leaf 841863304062557166928214392852)) (leaf 472101184289)) (.fork (leaf 57236277) (leaf 119311441764505)))) (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 141303956119745)) (leaf 455456154355)) (.fork (leaf 55614063) (leaf 99517413531813))) (.fork (.fork (.fork (leaf 4473315) (leaf 1119161876109595754168954421316)) (leaf 56630151028807)) (.fork (leaf 39729766433) (leaf 132505178546321)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 137997233135739)) (leaf 48453926946)) (.fork (.fork (leaf 4555201) (leaf 1228113899115955198964373520496)) (leaf 68726792233005))) (.fork (.fork (.fork (leaf 4366867) (leaf 817101480593356630685620125706)) (leaf 467537224469)) (.fork (leaf 56875785) (leaf 113812943986823)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 140204578398331)) (leaf 451026428647)) (.fork (leaf 55040553) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 4456857) (leaf 1049843277800734667185862017064)) (leaf 44535120453641)) (.fork (leaf 58384717) (leaf 129207986053219))))) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 139103322218709)) (leaf 53823291506)) (.fork (leaf 53762445) (leaf 83022725570691))) (.fork (.fork (.fork (leaf 4424129) (leaf 911196409186092210184164016176)) (leaf 475322802985)) (.fork (leaf 57645927) (leaf 123709085573265)))) (.fork (.fork (.fork (.fork (leaf 4276553) (leaf 141304224768237)) (leaf 458677773053)) (.fork (leaf 56007327) (leaf 102814874558491))) (.fork (.fork (.fork (leaf 4489713) (leaf 1168690358751333830316596461656)) (leaf 62129454243913)) (.fork (leaf 42951385169) (leaf 133606032564323))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 136905641205941)) (leaf 47245819920)) (.fork (.fork (leaf 4538779) (leaf 1228109365533442170262822191216)) (leaf 67626072694811))) (.fork (.fork (.fork (leaf 4342049) (leaf 747749031476021552104815771662)) (leaf 464852542219)) (.fork (leaf 56548065) (leaf 106115691372719)))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 140202833862815)) (leaf 443643552467)) (.fork (leaf 54843921) (leaf 96214716899371))) (.fork (.fork (.fork (leaf 4440533) (leaf 1010224360840251973481320742936)) (leaf 37933755179011)) (.fork (leaf 58384681) (leaf 124802288115811))))) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 138005018534011)) (leaf 52615184480)) (.fork (leaf 53188935) (leaf 72020360470531))) (.fork (.fork (.fork (leaf 4407803) (leaf 886434585716887172541300916262)) (leaf 473711993635)) (.fork (leaf 57416523) (leaf 120409073868827)))) (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 141304224686273)) (leaf 457066963705)) (.fork (leaf 55827081) (leaf 101716972740661))) (.fork (.fork (.fork (leaf 4489627) (leaf 1129071441495734758279360872520)) (leaf 61029808201775)) (.fork (leaf 42280214599) (leaf 132506789388457)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 577) (leaf 138001528610971)) (leaf 50467438656)) (.fork (.fork (leaf 4563499) (leaf 1252872095844639916863203786938)) (leaf 69823216672815))) (.fork (.fork (.fork (leaf 4407727) (leaf 827006209981051255601953849414)) (leaf 470624609051)) (.fork (leaf 57056031) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 140204713140347)) (leaf 452637237995)) (.fork (leaf 55253571) (leaf 99509627953203))) (.fork (.fork (.fork (leaf 4473241) (leaf 1084492905179650891422031331382)) (leaf 48934106603593)) (.fork (leaf 58399683) (leaf 130307766132963))))) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 139105066770555)) (leaf 435857973953)) (.fork (leaf 54319569) (leaf 87421443301511))) (.fork (.fork (.fork (leaf 4424169) (leaf 950815326183454880137596371008)) (leaf 478275953455)) (.fork (leaf 57842559) (leaf 123709890928797)))) (.fork (.fork (.fork (.fork (leaf 4292941) (leaf 653673446877058986333161201670)) (leaf 461496689413)) (.fork (leaf 56187573) (leaf 105015105871919))) (.fork (.fork (.fork (leaf 4506065) (leaf 1188490447982663666200514658400)) (leaf 66524279119913)) (.fork (leaf 43891023967) (leaf 134705544077493)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 136904835899593)) (leaf 46173003905)) (.fork (.fork (leaf 4538769) (leaf 1208304440598833875861399470184)) (leaf 66528440279127))) (.fork (.fork (.fork (leaf 4325755) (leaf 732911281978543932467369525284)) (leaf 464584073995)) (.fork (leaf 56515293) (leaf 106115557138605)))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 140202699514015)) (leaf 443375084243)) (.fork (leaf 54680061) (leaf 95119231787051))) (.fork (.fork (.fork (leaf 4440501) (leaf 1010224359954776731096469012504)) (leaf 31339772813353)) (.fork (leaf 58219437) (leaf 124801482793059))))) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 138004616012003)) (leaf 51944013910)) (.fork (leaf 5218508) (leaf 72018749857795))) (.fork (.fork (.fork (leaf 4407791) (leaf 846815668756404478836625424406)) (leaf 472369652513)) (.fork (leaf 57269049) (leaf 120407060602907)))) (.fork (.fork (.fork (.fork (leaf 4260129) (leaf 141303956250849)) (leaf 455724622579)) (.fork (leaf 55794309) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 4473337) (leaf 1129066605497276867736515969096)) (leaf 56630687948871)) (.fork (leaf 40266702889) (leaf 132506252353737)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 138001260109979)) (leaf 49796268086)) (.fork (.fork (leaf 4555257) (leaf 1247920940039696207939779362936)) (leaf 68727329169461))) (.fork (.fork (.fork (leaf 4407707) (leaf 822053845287203942044074016780)) (leaf 467805692693)) (.fork (leaf 56908557) (leaf 117110136316053)))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 140204578791547)) (leaf 452368769771)) (.fork (leaf 55220799) (leaf 97318524526737))) (.fork (.fork (.fork (leaf 4456897) (leaf 1064700371882249584611865968782)) (leaf 44535523156043)) (.fork (leaf 58384743) (leaf 130303738880045))))) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 139104664461493)) (leaf 54494462076)) (.fork (leaf 53942691) (leaf 85218258296859))) (.fork (.fork (.fork (leaf 4424161) (leaf 945862961526514563876414799934)) (leaf 476799378221)) (.fork (leaf 57809787) (leaf 123709622493337)))) (.fork (.fork (.fork (.fork (leaf 4276565) (leaf 141304358904001)) (leaf 460154348287)) (.fork (leaf 56154801) (leaf 103915996749877))) (.fork (.fork (.fork (leaf 4506001) (leaf 1178595087880760525202285363292)) (leaf 62129856897071)) (.fork (leaf 43219853397) (leaf 134702322065461))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 137997098901595)) (leaf 48051224604)) (.fork (.fork (leaf 4538849) (leaf 1228113899115955198962762645616)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 4358445) (leaf 767577834835439091427274178582)) (leaf 466194883345)) (.fork (leaf 56711925) (leaf 109411541508227)))) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 140203907735727)) (leaf 445120127705)) (.fork (leaf 54876693) (leaf 96217938911367))) (.fork (.fork (.fork (leaf 4440549) (leaf 1025081454921766890906921844766)) (leaf 40134925950981)) (.fork (leaf 58384687) (leaf 127008827564131))))) (.fork (.fork (.fork (.fork (.fork (leaf 643) (leaf 138005287166179)) (leaf 53286355050)) (.fork (leaf 53582199) (leaf 76425118900227))) (.fork (.fork (.fork (leaf 4424089) (leaf 911196409186092210183895384112)) (leaf 473980461859)) (.fork (leaf 57465681) (leaf 122610110881991)))) (.fork (.fork (.fork (.fork (leaf 4276489) (leaf 141304224751809)) (leaf 457335431929)) (.fork (leaf 55974555) (leaf 101716973658265))) (.fork (.fork (.fork (leaf 4489665) (leaf 1153833264669805403740172337234)) (leaf 62127843434573)) (.fork (leaf 42548682827) (leaf 132507057823917)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 138003542139035)) (leaf 51004375112)) (.fork (leaf 5014110) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 4407751) (leaf 841863303177095435342177665044)) (leaf 470893077275)) (.fork (leaf 57088803) (leaf 119311307448473)))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 141302345490649)) (leaf 454113813233)) (.fork (leaf 55417431) (leaf 99516339658901))) (.fork (.fork (.fork (leaf 4473289) (leaf 1109252612881106658073752371264)) (leaf 56628003282983)) (.fork (leaf 38655893521) (leaf 131404458745903))))) (.fork (.fork (.fork (.fork (.fork (leaf 681) (leaf 139105067163771)) (leaf 437468783299)) (.fork (leaf 54483429) (leaf 89619258433539))) (.fork (.fork (.fork (leaf 4424185) (leaf 980510172086854270676569718796)) (leaf 7147429601283)) (.fork (leaf 58022805) (leaf 123710025162911)))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 688339999733882083300511727622)) (leaf 461765157637)) (.fork (leaf 56335047) (leaf 105015240155183))) (.fork (.fork (.fork (leaf 4522393) (leaf 1188499817268455151218130681952)) (leaf 66527500754985)) (.fork (leaf 44964896879) (leaf 136903761928345))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 136904835899561)) (leaf 45636067449)) (.fork (.fork (leaf 4530727) (leaf 1198399711211152762293703704676)) (leaf 66528305913909))) (.fork (.fork (.fork (leaf 4325665) (leaf 713101823203226734181224775704)) (leaf 464449839883)) (.fork (leaf 56498907) (leaf 106115288703129)))) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 140200686117039)) (leaf 442032743119)) (.fork (leaf 54663675) (leaf 95118829920301))) (.fork (.fork (.fork (leaf 4440493) (leaf 1010214688548219814063071363096)) (leaf 22541129293829)) (.fork (leaf 58203051) (leaf 123710025212121))))) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 138004481663099)) (leaf 51809779796)) (.fork (leaf 5021876) (leaf 69827109511271))) (.fork (.fork (.fork (leaf 4407779) (leaf 846815668756377456688769843222)) (leaf 472235418401)) (.fork (leaf 57252663) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 4260119) (leaf 141303956250817)) (leaf 455590388467)) (.fork (leaf 55777923) (leaf 99517816021045))) (.fork (.fork (.fork (leaf 4473321) (leaf 1124119076801887445821395845190)) (leaf 56630687899719)) (.fork (leaf 40132468775) (leaf 132506252353681)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 138001260044443)) (leaf 48856629288)) (.fork (.fork (leaf 4555249) (leaf 1242968575382764907675556429942)) (leaf 68727060930605))) (.fork (.fork (.fork (leaf 4407687) (leaf 822053844696854088489839919116)) (leaf 467671458581)) (.fork (leaf 56892171) (leaf 114912858284177)))) (.fork (.fork (.fork (.fork (leaf 4227361) (leaf 140204578660475)) (leaf 451160662759)) (.fork (leaf 55056939) (leaf 97318524477487))) (.fork (.fork (.fork (leaf 4456873) (leaf 1059748007188411278803332268172)) (leaf 44535523156041)) (.fork (leaf 58384725) (leaf 130303738617901))))) (.fork (.fork (.fork (.fork (.fork (leaf 655) (leaf 139104127590573)) (leaf 54225993848)) (.fork (leaf 53926305) (leaf 84122371432583))) (.fork (.fork (.fork (leaf 4424133) (leaf 935920755438411884356153589818)) (leaf 475457037097)) (.fork (leaf 57662313) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 4276563) (leaf 141304358772929)) (leaf 458812007165)) (.fork (leaf 56138415) (leaf 102815008776219))) (.fork (.fork (.fork (leaf 4497955) (leaf 1178586625400023222798062420060)) (leaf 62129722466349)) (.fork (leaf 43085619283) (leaf 133606435217507))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 136905775308983)) (leaf 47380054034)) (.fork (.fork (leaf 4538825) (leaf 1228113899115946189564484649072)) (leaf 67626206978075))) (.fork (.fork (.fork (leaf 4342093) (leaf 767577834835439090877182820374)) (leaf 466060649233)) (.fork (leaf 56695539) (leaf 107211444477955)))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 140202833862871)) (leaf 444985893593)) (.fork (leaf 54860307) (leaf 96216999387271))) (.fork (.fork (.fork (leaf 4440541) (leaf 1015176725534081272640691126410)) (leaf 40133315338245)) (.fork (leaf 58384685) (leaf 125906229502117))))) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 138005152948451)) (leaf 52883652708)) (.fork (leaf 53565813) (leaf 72022507954179))) (.fork (.fork (.fork (leaf 4424081) (leaf 911196408632676376074215096368)) (leaf 473846227747)) (.fork (leaf 57449295) (leaf 122609573945543)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 141304224686305)) (leaf 457201197817)) (.fork (leaf 55958169) (leaf 101716973494325))) (.fork (.fork (.fork (leaf 4489631) (leaf 1148880900271092483464258715728)) (leaf 62127843418185)) (.fork (leaf 42414448713) (leaf 132506789388489)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 138003407790235)) (leaf 50601672770)) (.fork (.fork (leaf 4972718) (leaf 1257824460501553204927940493436)) (leaf 69825364418639))) (.fork (.fork (.fork (leaf 4407735) (leaf 836910939368709852820780105746)) (leaf 470758843163)) (.fork (leaf 57072417) (leaf 119307280507029)))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 141302345441489)) (leaf 453979579121)) (.fork (leaf 55401045) (leaf 99513654517813))) (.fork (.fork (.fork (leaf 4473257) (leaf 1084509830362490931463398277174)) (leaf 51129505521691)) (.fork (leaf 38118957065) (leaf 131403384971311))))) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 139105067032699)) (leaf 437334549187)) (.fork (leaf 54335955) (leaf 87421711769627))) (.fork (.fork (.fork (leaf 4424177) (leaf 965653078595662189055595044870)) (leaf 478410187567)) (.fork (leaf 58006419) (leaf 123710025097375)))) (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 688339998553290462583100424198)) (leaf 461630923525)) (.fork (leaf 56318661) (leaf 105015105904687))) (.fork (.fork (.fork (leaf 4506097) (leaf 1188499817268446144018875940960)) (leaf 66524279136309)) (.fork (leaf 44562194537) (leaf 136901614280857)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 136905372803301)) (leaf 46843117578)) (.fork (.fork (leaf 4538777) (leaf 1223161534459014884902752075886)) (leaf 67626072629275))) (.fork (.fork (.fork (leaf 4334095) (leaf 742796666782183246296282071052)) (leaf 464718308107)) (.fork (leaf 56531679) (leaf 106115691307167)))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 140202699579551)) (leaf 443509318355)) (.fork (leaf 54696447) (leaf 96210421899303))) (.fork (.fork (.fork (leaf 4440517) (leaf 1010224360840251973481186525208)) (leaf 33538661785629)) (.fork (leaf 58383297) (leaf 124801751244899))))) (.fork (.fork (.fork (.fork (.fork (leaf 633) (leaf 138005018271867)) (leaf 52212482138)) (.fork (leaf 53002939) (leaf 72019286728707))) (.fork (.fork (.fork (leaf 4407799) (leaf 846815668756404478836625522758)) (leaf 473577759523)) (.fork (leaf 57285435) (leaf 120407194820635)))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 141304224555201)) (leaf 455858856691)) (.fork (leaf 55810695) (leaf 100617059360903))) (.fork (.fork (.fork (leaf 4489617) (leaf 1129071441495703231432567619656)) (leaf 57731273482311)) (.fork (leaf 41743278143) (leaf 132506252353743)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 138001394393243)) (leaf 50064736314)) (.fork (.fork (leaf 4555259) (leaf 1247920940039705221736103870584)) (leaf 68727597867061))) (.fork (.fork (.fork (leaf 4407711) (leaf 822053845287203943693542785036)) (leaf 470490374939)) (.fork (leaf 56924943) (leaf 118207768879239)))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 140204578857083)) (leaf 452503003883)) (.fork (leaf 55237185) (leaf 97318524526761))) (.fork (.fork (.fork (leaf 4465183) (leaf 1079557465668652625655670014100)) (leaf 48933703852041)) (.fork (leaf 58384767) (leaf 130307497681093))))) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 139105066262651)) (leaf 54628696190)) (.fork (leaf 54303183) (leaf 86322064891931))) (.fork (.fork (.fork (leaf 4424165) (leaf 950815326183445870738781503552)) (leaf 476933612333)) (.fork (leaf 57826173) (leaf 123709622509721)))) (.fork (.fork (.fork (.fork (leaf 4292897) (leaf 141304358904033)) (leaf 460288582399)) (.fork (leaf 56171187) (leaf 105015105675311))) (.fork (.fork (.fork (leaf 4506025) (leaf 1183547452611514839356069757022)) (leaf 65427989127267)) (.fork (leaf 43488321625) (leaf 134702322327605))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 137997233119323)) (leaf 48185458718)) (.fork (.fork (leaf 4555177) (leaf 1228113899115955198964373258352)) (leaf 68723570810925))) (.fork (.fork (.fork (leaf 4358529) (leaf 812149115899509319876720771140)) (leaf 466329117457)) (.fork (leaf 56728311) (leaf 110511187370119)))) (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 140204577906811)) (leaf 450892194535)) (.fork (leaf 55024167) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 4440573) (leaf 1049828770395719859609753681960)) (leaf 44532435656713)) (.fork (leaf 58384695) (leaf 128108474425541))))) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 139100905971885)) (leaf 53689057392)) (.fork (leaf 53746059) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4424105) (leaf 911196409186092210184163819568)) (leaf 475188568873)) (.fork (leaf 57629541) (leaf 123709085524113)))) (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 141304224751841)) (leaf 458543538941)) (.fork (leaf 55990941) (leaf 101717107974297))) (.fork (.fork (.fork (leaf 4489697) (leaf 1158785629363652716749034520660)) (leaf 62129454243881)) (.fork (leaf 42686259806) (leaf 132507191861423)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 138003676356763)) (leaf 51272843340)) (.fork (leaf 5014111) (leaf 69826975162423))) (.fork (.fork (.fork (leaf 4407763) (leaf 841863304062557165278745624596)) (leaf 471966950177)) (.fork (leaf 57105189) (leaf 119311441666201)))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 141303419248833)) (leaf 454248047345)) (.fork (leaf 55433817) (leaf 99516876496949))) (.fork (.fork (.fork (leaf 4473305) (leaf 1109271653573446052925511303232)) (leaf 56628540203047)) (.fork (leaf 39058595863) (leaf 132503030849709))))) (.fork (.fork (.fork (.fork (.fork (leaf 689) (leaf 139105067229307)) (leaf 440421933773)) (.fork (leaf 54499815) (leaf 91819355463811))) (.fork (.fork (.fork (leaf 4432411) (leaf 990405230067978467210733617168)) (leaf 11545476112387)) (.fork (leaf 58039191) (leaf 123710025179345)))) (.fork (.fork (.fork (.fork (leaf 4309323) (leaf 698225385127853240133640929290)) (leaf 463107498759)) (.fork (leaf 56351433) (leaf 105015642808479))) (.fork (.fork (.fork (leaf 4522433) (leaf 1188499817268455153417690808416)) (leaf 66527500755017)) (.fork (leaf 45099130993) (leaf 136903762026649))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h ori sub fit),(bLLLLR h ori sub fit)⟩,⟨(bLLLRL h ori sub fit),(bLLLRR h ori sub fit)⟩⟩,⟨⟨(bLLRLL h ori sub fit),(bLLRLR h ori sub fit)⟩,⟨(bLLRRL h ori sub fit),(bLLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bLRLLL h ori sub fit),(bLRLLR h ori sub fit)⟩,⟨(bLRLRL h ori sub fit),(bLRLRR h ori sub fit)⟩⟩,⟨⟨(bLRRLL h ori sub fit),(bLRRLR h ori sub fit)⟩,⟨(bLRRRL h ori sub fit),(bLRRRR h ori sub fit)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h ori sub fit),(bRLLLR h ori sub fit)⟩,⟨(bRLLRL h ori sub fit),(bRLLRR h ori sub fit)⟩⟩,⟨⟨(bRLRLL h ori sub fit),(bRLRLR h ori sub fit)⟩,⟨(bRLRRL h ori sub fit),(bRLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bRRLLL h ori sub fit),(bRRLLR h ori sub fit)⟩,⟨(bRRLRL h ori sub fit),(bRRLRR h ori sub fit)⟩⟩,⟨⟨(bRRRLL h ori sub fit),(bRRRLR h ori sub fit)⟩,⟨(bRRRRL h ori sub fit),(bRRRRR h ori sub fit)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr_0 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xc0c25045318002002c0048015000e004c19583c507920e2c10d821d044e14a40ad826104d205b40ba817d030a0a140c9852f0462104421b8521034e067c0cb8289031206040bc817104da099428f82170a6a14c40e181bd055606c429d845507a208dc1158293052a06940ca81ab050e06bc0c382a902fe06ec0bb81c104e20ae410f81d10a7114ee0038013078e08b4291829b034a0672298c00100160cac1c5821b043a089c020852902b6098413481c70576074411b8539043e09c4139817704d605fc131818704b60a1c10c828f0a6e08a40588531017e025a29cc0010016000c0038013000a0c9419582bd05920f1c00e802903c214cc16d8311092e125416781ed05aa1204248805300b2012229bc011003a04940f0851d024607bc08d852d070a0e0426e45358002002c192832706520cb4197833d040e082c1088127025208ec095812f041e14d41208151048e052c09c8145027d147e000800b00120054001800700260014192832b057a0b241e383c907160074014821b043a089c0f0852902b60984134816d02ea05f40c282850326066c0d1852f046214cc16d84510842147c11b822d034a0a640ce81af032a0aa414381bb030e07040bf82b902ee0744138821f0622125c24a82cf03da0b54240849100a6016402445358002002c001800f00220cb4197801d024a078428e812303de046c2968533066e085c2658257012a097405f821901620e141c084dc8a6700040058003064a0c9c00e81e1090611fc0298059008914c600e812503c214740f7811b069a0ce422484cc8a470004005801500220c94193832906560cb4197833d0716007409282070416084410d821d044e049c094823b025604bc0f0851d024607bc08d852902b60984134816d02ea05f40c282850a5a14bc0ca828d050e08a40c3817f02ee05bc135826302ba096c12b821902a20e141c0814b028a04fc09c82470482083c1c3834d0672137405880bf012e02a426684490a3114be000800b00120054001800f000e004c0028011064a0c9c194832b057a0b241e283c7065a0cbc19e838b002e0074092802b040e082c108821b043a089c0938129047604ac09781db03c2147409181ef023614a40ad826104d205b40ba817d030a0a140c9852d087e115c21383f107e6085c115822d0526069414d81b1036e06ec0e0852f046a10442908237034e0ae414a852303a2065410f82870622061c0bf817702de09ac131815d04b6095c10c8151070a0e040a58145027e04e41238135048204c411f820f025a0e1c1a6833b047a1374106823901fe0b6c081849701ea07c416784c1041114be000800b0006003c0088325064e0ca419582bf05920cb4197833d0716005c00e81250062081c1058211043608741138127025208ec095812f0082076c0f081d90a3a048409181ef023614a40ad826104d205b40ba817d030a0a1429682b7056a06f415881c70372074c0d9829d034e0a540ca828d050e08a40c3817f04f605dc0b7826b04c6057412d8257043205441c283810296051409f8139048e04d4120823f041e0e1c19c833b09ba083407682db01e60364264840103ee0ed4119822306061282296c0010016002400a800700260cac1e283c707920e2c10d821d044e01040ec851d0242048c294838307f60da41b7836d0432096c131826b02de05dc0bf8187050e06540ce81a50a3e085c2958231087e0fc41f9822b045a0a540d38521053a10440d9823503720adc0de452b8002002c0038013064a0c9c194832b078e0cb4197833d0716081c1058211043608741138127025208ec095812f0266091409b813d0286052402081d9038a06fc15681b30a561494116829b053a06c40d382ab033e06f41598197038608cc14481c7031207240c0817902e209b4132825d04ae0544127814b042a051416f813f0496084c17e84848a5700040058009002a001c0098005064a0c9c194832b057a0f141e3832d065e0cf41c58125040e082c108821b043a089c0938129047604ac0978133048a01040ec81c50a3a04840f7811b08220c3c29081a7033e0a540cb822b05120f440c4822d03020a6c0bc81b102e209cc155826d043e06f415982650622070c119825d038e095c0e481cb02a2121c0a58347028a04fc125821305fa121228fc009002a001c00983c70842149c11684110536147c0d845298002002c001800f064a0c9c194832d065e0cf4103820b0422049c094823b025604bc0998245026e04f40a18149029e055412a8151042e052c1b98145041e04fc1208139048d149e0048015000e004c1e383c90082076421c8427084208d4118822d056e0a6c0de82ab036114960048015000e004c1e2804103b210f41e8823504560adc14a81bd034e0aac0d881ac8a4700040058009002a001c0098325064e0ca419583c5065a0cbc19e838b040e082c108821b043a089c0938129047604ac0978133048a04dc09e81430292053c21383f1042e08ac12a829502b60654130828704d2061c138817f02ed14860048015000e004c1e383c9008206b40d885210462115c1f98237045a0aec14e81c3036606f40dc4521801200540038013078e01040ec81c5037e0aac15681bd0366070c14e82bb045a115411b451f801200540038013079201042288427046e08c415d82ab038606f228ec11f0239) (ReplayFast.packedGroup 5 0x4e4143822903760ac409f8187056a05140bf827b038e0aec0a58177039e074c11b816f0a6a09ac131815d04b6055c10c82510a6e03b407980d909920d940ef8215063e0b7c18c848d06b2122a29ac00100060afc16480310a3a048429982db03ee10041da823304460c0c2504539842e14e429a45238002002c003801306560f1c1e4838b04360874113804103b207140df852f04620ab40d9816104ca09ac136816f02e205dc0bc817f0302061c0c48287051206540cb8525033e08b414e81a68a7300040058009002a000c003801300220c94193832906560afc16483c5078e0f24196832f067a0e2c00b801d024a00c4103820b0422086c10e8227024e04a411d812b025e04cc1228137027a050c0a4804103b607840ec81c5037e1474090812303de046c294852d0a5e08c415681b30a660b6c1a683390a7208b414e81a7033e065c1448189030205e40b8826d04ca148c0ce8295034a08ac14d81b1055606f415981c3056e071c15d823503a607540eb8459085e10d42198237063a14f40c38281050e0a3c114853f0a6e086412d825d04c6095c1358151049e05bc0a5817704ee051413e813f049614ac05f80ad099207dc20083b50466088c18184a08a570004005800700260f241e6838b002e007400f81250066076c0f0851d024207bc08d852f0462024c04b809d099a07e41dd83bd04420894172832109c612ec1a7836703c6084c10a84a905860b1418c82ef05fa120429584b5011211bc048808f096d14fe00b801d03b6078429680b101aa03b405f80d701e6025c06780d9099a13241e1845d0a3514f6000800b0006003c19582bf05920e2c00b801d0062086c10e81db03c2147409081230a52056c130826902da05d42968533066e0b6c0bf827b02ee05bc135826304b6086429b80d501da035c07980cb019e036426484c303ee0e5411184a1060608cc200846d09e6146a291c0010016001c009801106560f3419e838b002e007410d821d044e076c0f0851d024614a40ad826104d205b40ba817d030a0a14296852f032a0a342918287045210bc0c3817f02ee05bc135826304b6086429b84670162035407680bf01ae03cc04b80a3019e0364266850109920f0c21a84330a3514e6000800b00120054001800700260cac15f82c9078a0f241c58017003a00c410d821d044e01040ed81e103b21474090852902b60984134816d02ea05f40c28285032614b429782310a660b6c21e83d10a4a08d41158195051a0adc1498287045206940c381ab02fe09ec0d78177055205bc0dd82b104d60ad413181c704b6074c10c853701da03cc06c84c903ee10041da82330446)) (q (ReplayFast.packedGroup 4 0x3410d821d044e01040ed81e103b207140df851d024607bc08d85290a5a14bc11882ad036614cc19b82db0a4614e420c837d06f60ddc10b8527070e0ce410c825b04c609ac0b7817702fe061c1438195033a14940d2822d05360a740d882a5034e0aac0cf8295037a0acc0cb828f0456070c15b828904520f2c0e38235031207440e9842f0866060413e853502f2132413980d101b2087c06b80f30182030c07384d3097a077426083e303e208bc17984968a4f000400580150006003c003801300220c94193832906560f1c1e4832d065e0cf41c5801d024a081c1058211043608741138127025208ec095812f008207840ec81c5037e147409181ef023614b42978231055a06cc2998337041e132c12080950212091c05f8119027202c408b813f028a052c0a8825702ba0974131821904d60e14221816f09be05dc0bf8187050e0654292822d0a320a7423381a70452067c14745398002002c00480150006003c0038013064a0c9c194832b078e0f24196832f067a0e2c00b801b003a081c1058211043608741138127025208ec095812f0082076c0f081d90a3a0484091852902b60984134816d02ea05f40c282850326066c0d1852d0a5e08c429c843908a210841b98527046a08b410781a5056e0a64120819d035e091c0ca828d0552) (q (ReplayFast.packedGroup 3 0x14740f7811b0a5e14cc19b852d082210dc28f85310a42085c0d3819f032e0a240c4818102f205c413682650a52083c26582410212091c08c8139022e04fc0a2814b02a2095c0ae825d04c60864135844302de14640bb83d102fe08ac0c38295032a0a1a294c0010016002400a800700260cac1e283c90716049410d821d044e010428e81ef023614a429782310a5a104421b851f0a62148410b81a7070e110410c823704b60aec13181c304d606f40b782ab02ee06c40bf853b030e0f44143822b052a0652296c00100160054001800f000e004c002801106560af416483c5078e0f24196838b002e006400e81250056) (ReplayFast.packedGroup 1 0x2002c00480150006003c0038013064a0c9c194832b078a0cb4197833d07160494103820b0422086c10e8227024e04a411d812b025e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_0 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_0).2 = 0x4001100000000000200008000000081040001010401801241000260 := by rfl
theorem last_0 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4001100000000000200008000000081040001010401801241000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_0 ok_0
set_option maxRecDepth 65536 in
private def pr_1 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x48c295826502ce05bc0bb817f030e0a1c0ca819d0a420694116829b036214f421b843f085e12cc118831d055a06cc152829d034e067c14a8197051e08ac1448229086610d40c4851f03020ed42188179098e09cc068821f01ae033c28d820508d608bc17982eb095d14f6000800b0006001c0098005064a0c9c19582bd05920b2c1e383c9003a00a4113804103c2076424081c500a601940df805900d60114024805d08fe0b6c29d8231055a0aac0d981bd053a0adc0d38235033e065c1448189030205e4139821f0622125c24a82d303da124229dc009002a001c00983c508ae0fc4292822b037a0a540dc81a703660a72295c0110a3a048c12e852b070a086229cc0010016002400a800700260cac1e283c707920e2c10d82270a3a0484091839506ea0d7c1fb852b04ca059c0b7817702fe061c1438195033a0694290822d053606c428f8231087e115c1f88525045606f414a81b9034e06cc14e451f8002002c19582cd07160074092821b044e01040f081d9038a06fc28e81ef023614b410b82ad055606cc159829d034e067c0cb828f051208a40c4818104fa05e411181710a5205a413385330a6a084c1268141028e05340a9825904be086429b84dd06f2147a29bc0010016000c0078325064e0b2c196832f002e00740ed81e10902014c02c804508fe0cdc29680b101da02fc079809501b2132c19c84c88a6b0b3400b812503b614740f7811b069e133a299c0010016000c0078325064e0b2c196832f002e00740ed81e10902014c02c804508fe0cdc29680af01ee02fc081809501fa132c19c84c88a43002400a800700260f141e4843d08aa0fcc1e88525046208ac0de82950556069c0d881ac8a3f00040058009002a000c007800700260c9419382c905960b341e283c9065a0cbc1c58017003a049400681db03c212040298059008a11fc19b851d03de046c2968443070e132c04a80e9021202fc0798119015e02c405980b70172038408b84cf09be138428f843d07e60f442928231045606f414a82ab034e06c40d6451f801200540038013078a0f1c1168527087e0fc4292822b037a0a540dc81a703660a72293c001001600540038013078a0f3419e838b006a14b428c850108e211b4234850303f61412295c0010016000c0078325064e0b2c166832d065e005c00e812503b60784240805300b2011423f83370a3a07bc08d852d042e057c12e82590432054c0a6814702820934109834f099e02bc06d80bf01e6025407684cb070e1372296c0010016002400a8003001e001c0098005064a0c9c194832b057a0afc16482cb078e0f24196832f067a0e2c00d801d024a00ac01982070416084410d8227024e04a411d812b025e0784240805300ca01640358045009a014402e805f08fe0b6c28e8121024607bc08d8417083210e4228842708420dcc20a8413046208b41078241048e14940de82ab03620a6c0d2819d032a0a1c0c3817f02ee05bc0b382650a5e14c4296839703be0cfc198852b072a0d7c1cd852704c605940b6827102ea09d410f817d04f6061413f8223050a089416c8193051a0b8c250819b04520c5418181a309660a6419081af0546129415481f906360ac428f82210466125424982f303e208bc1f7846509aa13f404c80bf016914ae000800b000e004c008832b079a0cf41c58017003a00c410d81db03c2147409081230a56086426e80b101aa03b405f80d701e6028c06280d90a02131c1e581f70a4e135c13183f507f20594290816d044609ec0ba452b8002002c003801300220cac16683c50716005c00e80310436089c0ed81e10a3a0484091852304b60974131815702ca054c0b6814d02ea051c0be827b0282061412682850426064c1b084cf0526034c07b822b01ae040c06280fd09ae131c1fa83f903ee1484111452d8a5a14aa298c2cd0a3a048c1c1836d0432084c12e824d02ae05040a9814d028d14ae000800b000e004c00883cd067a0e2c00b801d03b6078428e8123098602b406c80fd017e03cc08180a301da03dc28083cb0a5514be00882cd024a14740f7811b07020d5c10c821304ba09340ab814102a605340a3452d8002002c001800500220c94193832b057a0b24165838b002e0074092821b044e076c0f0848100a6019402c806b008a017423f82db0a3a048409181ef02360e541b5835f0a4e098c0b2816d04e205d410f817d04f60614111828503260a340cd822903460a640d782a305520ac429484c901b203f4079810301da03dc29583df045e0bcc17584968a570b3400b801d024a076c0f0851d03de046c26e821904ba055c0a9814d028e05041268213069e133a294c0310a3a048420081f704660c0c290452780220b3400b801d024a076c0f0851d03de046c291815d04b6055c10c81530702053426e814701da0504079824d01b6084c1a784ce8a4b002400a804103b2070c15b82bb046a104411b45238002002c001800f064a0c9c194832d065e0cf4103820b0422049c094823b025604bc0998245026e04f40a18149029e055412a8151042e052c1b98145041e04fc1208139048d1486000800b00060c9419382bf05920b2c00e802f03c21204029806500b201ac022805f08fe0b6c0fa84a08a3f0004005800700260c9419582cb078e007401481e10902014c02c804903da124228ec11f0239) (ReplayFast.packedGroup 6 0x59413145238002002c003801300220c94193832906560b2c16683cd065a0cbc19e838b002e007409282070416084410d8227024e04a411d812b025e04cc12281db03c214740f7811b0a4614b410b851f048e04d41208131041e04b41a68339047a08e410483550a5e096c12e826304ae05940a8816d029605d40a2817d027e061413f824b050a084c146834f0a6a08a405780db0a660edc05f80f3044a024c04e80e705c612ec26083b109c514e6000800b000e004c0088325064e0ca419582cb059a0f141e383cd065a0cbc19e838b002e00740128125040e082c108821b044e049c094823b025604bc09982450082076c0f081d9038a147409181ef023614b410b851f048e04d41208131041e04b41a68339047a08e410483550a5e067429081a5045a0a6c14e81b1054a069c155819f052a06f4159819704560a241e58189030205e429c816704ca14c429284410a52149c10c825d04ae05440a58145027e092c109834f0a6a02bc06d8533017e03cc0498097013a039c25d84cd098207a41d583ad09c5149e000800b00220c94193832905960cb4197833d003a0494103820b0422049c0f0851d024607bc08d851f048e04d4098812d047a08e410483550a5e0e1426e45298002002c0038013000a0044192832706520b2416583c5065a0cbc19e838b002e0074092802b00620034103820b0422049c094823b025604bc0ed81e10a3a048409181ef0236147c1238135048204c4107812d069a0ce411e823904120d5429780b101aa03b407f8537017e035c079810303ee025c06380cd01b2037c07a80f9099a130c26084bf077e111c222839507ee07c41ea84f109d6138420385028a6300040058009002a000c0078011064a0c9c19482c905960b34196832f067a0e2c00b801d024a0034103820b0422049c094823b025604bc099824503b60784240805300b2011423f833705b6147409181ef023614b410b851f048e04d41208131041e04b419c823d047208241aa852f086e11642178435086614c4109824b027e05140a5815104ae097410c83870a52137405880d501da02fc06b80f3014602a406380cb019a033c06c80e309860e5427084f30a4e146a298c0010016001c0098011064a0c9c19482c905960f14196832f067a0e2c00b801d004a04940158031006a0034103820b0422049c094823b025604bc0ed81e1090201dc03e80710a3a048c0f7811b0a3e091c09a82410262083c096834d067208f411c820906aa14bc1a78535015e034c06d80f70a6602fc06b80f3020607dc04980c7019a039c07e84bb0982130c0f481f1072a123c27081fb0a0514a6000800b00220c94193832905960cb4197833d003a0494103820b0422049c094823b025604bc0f0851d03de046c28f8247026a0904098820f025a0d3419c823d047208241aa852f08ce0e1c26f80b101aa14dc05f80d7012e033c26683c30a3514e6000800b00220c94193832905960cb4197833d002e00740928207041608441138127025208ec095812f03b6078428e81ef0236147c1238135048204c4107812d069a0ce411e823904120d54297816f04e605dc10f817f04fa061c143828f045214e426080e701e603642648529076a088a29cc0010016000c0028325064e0ca415e82c905960cb4197833d003a00ac103820b0422049c0f0848100a6019402c806b008a017423f82db0a3e091c09a8131025a08f411c820903e20f8c24b82f3045d14be000800b001200540038013064a0c9c194832b05960b341e383c9079a0cb4197833d07160074103820b0422086c1138127025208ec095812f0266091402081e103b212040e28053037e01640218047009e014428e8121024614b410b851f048e0904107833907060fec1b4836f06da0864109824b027e05140a5815104ae0974132816702de05dc0bf8187050e06540ce8521034a08b414d81b10a7a10dc21f84b304620c7415682ab03660acc14e8233034e0bfc191819f032e0a240c4818102f205c40b4826704be0964128821505be0c64254848d05c611f228fc0010016002400a800700260cac16683c707920e2c10d8227008207640e281bf0a3a048c2968217027204fc0a2814b02a2095c0ae826302ca05b40ba817d030a0a140c9851f0a5e14e41c1836d0a6208641098265049a059c0a0816f028e05dc0a6817f02a6061c12c828704be0654133819d0a4205a40d2822d02e20a6c0bc81b1030214f40c4843f051208c40cb82ad033e06cc14e81a68a5f00040058009002a001c009801106560b341e383c90716049410d8227008207640e281bf0a3a07bc08d852d042e0e041ab852f0432084c132824d02ce05040b7814702ee05340bf8153030e0964143825f032a099c0ce852102d206941168171053605e40d881810a7a062421f82890462065c156819f03660a740d345398a7214aa28fc0010016002400a80070026004419582cd078a0f1c1e4838b0436089c02081d9038a06fc28e81230a5a085c1b083cb042608ac1268293028206940a3814d02a609640af826502ce05bc0bb817f030e0a1c0ca8521052a08b40d3829b053a06c40d9853d055a10fc118452b8002002c0048015000e004c002801106560b2c1e283c707920e2c00b801d007e086c113804103b607840ec8481038a014c04181bf00b2021c02880810a3a)) (q (ReplayFast.packedGroup 3 0xb2c196832f067a005c00e8125040e082c1088127025208ec095812f03b6078428e8121024607bc08d851f048e04d41208131041e04b41a68339047a08e410483550a5e0d0c1af84bf0986039c07980d88a5b00040058011064a0c9c194832b05960b34196832f067a0e2c00b801d024a081c10582110436089c0938129047604ac0978133048a076c0f0851d024607bc08d852d042e147c1238135048204c4107812d069a0ce411e823904120d54297852304320e141c384dd016203b407f8537017e03cc081809701b603d426685350982084c1df824b045204fc1468145050a052c0c2815102fa095c0ba815d02da) (q (ReplayFast.packedGroup 2 0x14b40b382648a43002400a800700260f1c290822d0a7210fc29d4539800e004c1e4804103b207140df8231055a06cc29c453d801200540038013078e0f24113804103b207140df816f02ee05fc0c38287032a067429081a5045a0a6c0d8853d087e08c415681b30a711476000800b000a004419283270652) (ReplayFast.packedGroup 0 0x800b06560e2c10d82270a3a14f42908195050e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_1 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_1).2 = 0x4001100000000000200008000000081040002010401800241000260 := by rfl
theorem last_1 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4001100000000000200008000000081040002010401800241000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_1 ok_1
set_option maxRecDepth 65536 in
private def pr_2 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 5 0x4c0088325064e0ca415e83c707920f34196832f067a0e3c00e8021004a0494019803b001a081c104820b0422049c11c823d025a04c409a8247027204fc0a2814b03c21204029807700b201f4022804f00a201b4037847f08f20cdc16e81e50a3a048409181ef023602b406880d9017e035c0798093012a025c04d80a10182030c07680f1099612f41a68339099a07e429484b3046a113c18e842f086614b41c083df06a6086411784bb04be0bbc0f48259090a12a412882c50402136c10a452d8002002c001800500220c94193832b057a0e2c1c7801d024a086c0f0848100a6019402c806b008a016c23f851d024207bc163811b0a4a1374269821907b60d441a2825d0976121c13283910732059c27b8273043e0bcc11783eb07ca11ac2884529801200542088529046d14ae000800b0006003c0088325064e0ca4196832f067a0e3c00e8125040e08241058211024e08e411e812d02620784240805300b2011423f83370a3a048409181ef02361324263833906ea083c2658243012a092405f813b016205040a3814d02a6096412f821907021372294c0010016000c0078005064a0c9c19582bd05920cb4197838b003a049410d822703c21204029806500b201ac022805d08fe0cdc16d851d03de046c292815d04c605940b680e901d6132c1a68339099a11242228229051e0a1c0c3817f02ee09d41388221043e0c4424b82d50929149e000800b00220c94193832906560cb4197833d07160e3c00e8125040e082410582110436089c0938239047a04b409881e10a3a048c0f7811b0a4a0574131816502da05d40be8185050a065414682870452061c1d9817f02ee05bc0b3826502be097410c8383070a0e04293821704b2054c0a68147028204ec1248243041e0e1c19c84dd099203b407980d88a4f000400580150006003c0098011064a0c9c15e832d071e007400681e10902014c02c804508fe0cdc20c841309ba035407680d701e6030406180d901ba12f426484d3071a0f641eb84e68a4b00040058003001e0c941938329065a0cbc19e82070412082c1088127047208f40968131026a091c09c813f028a052c0a8815704ae054c10b814d06e6051c1078141048604ec1244523801200540038013078a0f1c02081d9087e0fc41f98235045608b415b8295037a069c0dc81b3053914860048015000e004c1e383c9008206b40d885210462115c1f98237045a0aec14e81c3036606f40dc4521801200540038013078e01040ec81c5037e0aac15681bd0366070c14e82bb045a115411b451f801200540038013079201042288427046e08c415d82ab038606f228ec11f0239) (ReplayFast.packedGroup 4 0x83c1bf84410672085411b84c9058a104406c8485046a03cc177843308de03c4287822e8a4300040058003001e0c94193832d065e007409281e10902014c02c804508fe0cdc28e81ef023614b41c384610996145404a80bf017914ae000800b064a0c9c194832d065e0cf409282070412082c1088127047208f409681310a3a07bc08d852502be097412c821902a60e1c0a6820f028e090c0a0813b049114a6000800b000e004c008832b078a0e2c00e81250436089c0f0851d024607bc08d852502ba098c0b2816d02ea05f40c282850a5208ac2918195051a063c14382290312061c1d9818102fe05e40bb817102de05a40b3826704ca097410c8383070a0e0429584dd01b203cc07645238012005414a8523034e10442904523801200540038013078e0f2402081d9038a06fc29182950462069c15681ad036606c414e82ab045a06f421e82b7046914a6000800b000e004c008832b078e0f241c5821b044e01040ec81c5037e1474091852d07a20fc41e58527045a08c40ce82ad034a06cc14d829d03620a940d382ab033e06f4159819703860adc119828905760ff41fd8189030205e40b8816904ce14a4295452d871e007401081e1090201dc03e806d00de11e416e81e50a3a048417e82f9090914a6000800b00120054001800f000e)) (q (ReplayFast.packedGroup 3 0x8c4155851f037a104415b82348a5b00040058009002a001c0098011064a0c9c194832b078a0f1c1e4832d065e0cf41c5838f003a008409282070412082c108821b044e049c11c823d025a04c409a8247027204fc0a2814b008207840ec8481038a01dc0df807d00da01bc23c82dd03ca1474090812303de046c29682170a520f741be852b04ca059c0b7817702fe061c1438195033a148c0d2822b07a20fc4116823105360ab40d882a503660aac14e81bd0566069c0e182b70466067c15d83fd07f610142048197051e0a241148189030205e40b8816904ce148410c825f04b2054c128814d028e050409d82490486) (q (ReplayFast.packedGroup 1 0x574131816502da05d40be8185050a064c2968421045a147c0d8829b034a0674149822b0796149a28fc009002a001c00983c9008207642968439084e) (ReplayFast.packedGroup 0 0x40058009002a001c009801106560f141e3838b0436089c28e81230a4a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_2 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_2).2 = 0x4001200000000000201008000000081040001010401801241010260 := by rfl
theorem last_2 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4001200000000000201008000000081040001010401801241010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_2 ok_2
set_option maxRecDepth 65536 in
private def pr_3 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x53c02081d90a52069c0cf8197051206240c0817902e205a413385410a86085c12a815b04c2058c0b581730a4214e4132816702de09cc0bb821f02fe061c1438195033a0a540d2822b07a20fc41168231053606c415581bd03860adc0e382bb03a208dc29f845904691486000800b0012001c009800506560f1c1e4838b024a00c410d82270a3e07bc08d81f707660ff41cf839d04520a3c143818702fe05dc0b7816704ca057c29882590a7608541b283670a42148c29e852d0432096c131816502da09c40ba821f0a5e0c4402b84b300b2014229dc00100160044192832706520b0c196832f067a081c1058211024e04a411d812b025e04cc122851f024614ec12883610296084c0a2813f04951486000800b000e004c19583c5078e0f241c581250436089c02081d9038a147c0f7811b06ca0d9c29082330566148c296821904b6098c0b2816d02ea05f40c28285051a067414a81a504560f441f8822d04620a6c15581b08a470e3c00e81e10a3e048409180b101da02fc079809b01b213641b184c28a43000400580090006001c0098327057a0b2416783c70792147416d851f02420c5c18184b304460144030807b010a09e413d805900d601f4043827f02ea0154031806700e601fc112826f08f61484182821f0946124c17285228a8700040058009002a000c007800700260c94193832906560f1c1e4832d065e0cf41c582070416084410d8227024e04a411d812b025e010428f812108a2109c2108373082a08dc118822d041e0aec12081c3048e06f409c82ab027e06c40a2829b029606940a8819d02aa06540ad828704c2061c0b1817f02d605dc0b9816f02f6059c0c182650506057c0ac8547042a15141d983fd073a150c114828b051a066c14281a3030a149c13c82330606088a2a3c01105860e3c092851f024607bc08d825104a6055c0a6825d028e08640a083810a5a0934076821301e60d841a780db099d15161c7801d024a078428f81ef02360d941b384d90992026c05f80ac8a8700c411381f707660e74114828b051a066c14281a3030a0a6413c81af04460aa429281bb03a60ae40e045418002002c001800f064a0c9c19482c3065a0cbc19e8207041608440938129047604ac0978133048a147c091838306de0db410c82150426097c1258159027e094c0a2814d0296051c128814104b2093410b824706e6090410745398a6214e229fc0010006001415e82c9059e147416d8311092d14f6000800b064a0c9c194832b065a0cbc19e838b071e007409282070416084410d8227024e04a411d812b025e04cc1228137027a050c0a481e10a3e048409181ef023614c429c83b304520a3c143818702fe05dc29e816504c6057412d82570432093c2968215016203b41b28367017e03cc04d80d909b20d8c261453d8002000c15e82c9059e147416d816d04e205d410f852f092e01d403e80788a7700040058325064e0ca4161832d065e0cf41c78125040e082c1088127025208ec095812f0266091409b813d0286052428f81ef0236093c1288257029609740a28219027e14b412580ed042603cc1a780db099d14e6000800b00120054001800f000e004c00882bd079a0cb419e838b071e007400681e10a3a0cdc28f81230a72095c12e8219070a14b405880d501da14ac05f80d701e6109c21084130146030406180d901ba140425e84c90796134c1c683d907ae139a29cc00100160044192832706520b0c196832f067a0e3c00e8125040e082c1088127025208ec095812f0266091409b813d028605240f0851f024607bc08d8151049e052c10a814506ca0d9c09f84c9049603f4109810306c203dc2674533802a003c20c821704b200040058325064e0ca4196832f067a0494103820b0422049c094823b025604bc28f81ef023614cc12b825d04320e241c38215041e0944120814b048e051409f81388a6f00040058003001e0c94193832905860cb4197833d040e082c1088127025208ec095812f0266091428f812307060db410c821304ba092c0ab813f02a605140a6814b028e05440a08257049a085c12383730482083a29ac2c1063a0c6424445338002002c192832706520cb4197833d024a081c1058211024e04a411d812b025e04cc1228137027a050c0a4851f03de046c0a8824f029608540a2837f027e083c09c8247048114c6000800b00220c94193832905860cb4197833d024a081c1058211024e04a411d812b025e04cc122851f03de046c1c083570432084c12e824b04ae04fc0a8814b028914be018822703ee0ecc1ce85250452088c147827b050e061a296c011003a078428f8123070a1372295c0010016000c007832d065e0e3c00e81e10a3a0cdc05880ed017e03cc04a80d909960ce42644529801200540038013078e0f2402081ad036214a4118845707e608dc11682bb053a070c0d981bd037114a60048015000e004c1e3804103b207140df82ab055a06f40d981c3053a0aec1168455046d149e0048015000e004c1e383c9008211442138421046e08c411682bb0532070c0d782b1055114960008003057e0b24017851d05b607d425045238002002c0038013064a0cac1e3802903da1242290c0010016001c009832706560f2401681f30935147e08f811c8a3b00040058003064a0c9c00e81e1090611fc02980590089) (q (ReplayFast.packedGroup 6 0xb3c1e283c707920e2c10d82270082076428e82db0a52069c0cf8197051206240c0817902e205a4133851f0a6e150413282df02ce05bc1398177043e05fc0c38287032a067414a81a504560f441f8822d04620a6c0d882ab037a070c15b81c7057607340e8853f092e08d41a084590a6a08da28fc00100160044192832706520cac161832d065e0cf41c5838f003a0494103820b0422086c1138127025208ec095812f026609140f0851f024607bc08d853d02ce09940af854305be14cc290826302ca05b40ba817d030a0a140c9819b0346149429c82170a5614c4296821904ba095c0a8814b028a04fc09c824b048e084c1208361069e133c10780f70672040c07e84c88a73002400a800700260f1c1e48227008210e42288427084208c41168299035e0aa40dd81c10a7208d4208823705760ae40e181d1037a14fc155821f036209c414d8177034a05fc0ce8187032a0a1a29cc0010006001400882bd05920b3c113804103b2147416d82b7056a06f40e382bb055607340e88237036214d414d8341034a125c0ce821f032a09c41438177030e05fa292c031044e14a40d3819f03ee0ecc1fe839d04520a3c2928287030d1486000800b0006003c0088325064e0ca4161832d065e0cf41c78125040e082c1088127025208ec095812f0a3e048c0f7811b02ba055c0a9814d028e0504290821706e6083c12082470272093409f8213028a0d841ab834f0296133c0a880db02aa03cc12d80ed0a5a0862290c00100160c941938329065a0cbc19e8207041608440938129047604ac0978133048a04dc09e81430292053c12a85310a4114960038013078a0f1c1e48227008207640e2851f024214a40d3817d04f606141118285051a067414a81a504560f441f8822d04620a6c0d882ab037a0acc0e18233038e0c0c0e985248a4300040058011064a0c9c19482c3065a0cbc19e838f024a081c1058211024e04a411d812b025e04cc122851f024607bc08d815d04b6095c10c81510a5a052c076814501e604fc06d824b04260d841a784ce8a67000400580150006003c003801300220c94193832906560af416183c5065a0cbc19e838b071e0074092800d040e082c108821b044e049c094823b025604bc0998245026e04f40a18149029e078428e83370a3e048409181ef023614a40d3841906fa0dec1bc821704aa09640a9814d028e05042998521070e0ce410c825b04ba098c12b816502a205b40a58175028a05f409f818504960a141098361099e02bc06980f7017e035c08180a90182030c07e84bd0992130c1d983750452134c1468425052a08ac1f884330a311486000800b0006003c0088325064e0ca4161832d065e0cf41c78207041608440938129047604ac097851d066e147c091820f0996090404a8247017e0934057821306c2133a299c00100160c941938329065a0cbc19e8125040e082c1088127025208ec095812f0a3e07bc08d844308820864107825d0482095c12381510272052c0a2813e8a8714cc2a1453d800e004c1e283c70792089c29481a7033e065c1448189030205e40b7827302ee087c0bf8187050e0654147819d052a08a40d2822b07660f441f8853d045a08c429f829b03a206c40e382ab038606f2294c009002a14a420885208a67057c29945438002002c0048015000e004c0088325064e0ca419582c3078a0f34196832f067a0e2c1c78125040e082c108821b044e049c094823b025604bc0998245026e04f40a18149029e147c09181ef0236150c22784110a42069c0cf8197051206240c0817902e205a413385410a720ecc1fe839f04520a3c143818702fe05dc0b7816704ca057c0ac8547042e095429882590a7608541b283670a4614b410c825b04ba098c12b816502a205b40a58175028a05f409f818504fe092c142822504260a341908361052a133c11580af07e202fc04d80a70a26136a2a3c0010016002400a8003001e001c0098011064a0c9c194832b078e0f24196832f067a0e2c09282070416084410d8227024e04a411d812b025e01040ec851f03de046c21c842708420dcc11a8231045a083c15b8241037a091c1558139036204fc14d8145034a052c0ce81510a8e0a340aa8215050a0d941b381850a4605f40ba816d02ca098c12d8219070214b229cc00100160054001800f064a0c9c194832b065a0cbc19e838b040e082c108821b024e04a411d812b025e14f40b3826502be14e40ac821706e6105410785450482085412381390a8e04fc0a581448a7b00040058009002a000c00780070026001400882bd05920b3c1e283c707920cb4197838f003a0494113804103c207640e281bf0a3a0cdc16d851f03de046c0b7827302ee087c0bf8187050e0654147819d052a08a40d2822b07a20fc4116823105360ab40d882a5055606f40e182b7038e08d40e884390866125c179822f07be0f941f5846b0a1602ec07880bf01e6025406c84cb06721322290c009002a001c00983c7079201040ec81ad03621484118843f07e608d411682b7053a06f40dc81b28a43002400a800700260f1c02081d9038a06fc15682ab036606f414e82b7045a10f411a45438002002c0048015000e004c192832706520cac1e283c707920cb4197833d0716081c10582110436089c0938129047604ac0978133048a04dc09e81430292) (ReplayFast.packedGroup 0 0x40058009002a000c0038013000a004419582bd0592)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_3 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_3).2 = 0x4001200000000000201008000000081040001010401800241020260 := by rfl
theorem last_3 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4001200000000000201008000000081040001010401800241020260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_3 ok_3
set_option maxRecDepth 65536 in
private def pr_4 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x8cc14582b30336068c14c81af05560aa40d882a305620a6c15b81a5033a0a4c146822b050a06140be827902ea088c0b684a102ca0d6c18a8263090a08d412d81fb05de10bc2198219045e0e0c23483e10a16137c07d810301fd14ce000800b00120054003801300220f3419e838b0666007409281e10a3a07bc08d834b06aa14dc2998229075e130405580e70a5602fc07984270146036406e85010a460e3427483cf09c914ce000800b00120054003801300220cac1e383c907160ccc00e81250056086c113804103c2076428e81ef02360d2c1aa852102b609840b1816b02e605ec0c182830a6e08b4145819b03460a642998231085610b421f84270a6214ac29481b1098206dc0f883e10a5e08bc15281b90a5a06f420882b7046914be199801d004200fc02081e103b2120403b808300fa021c036806f010211e416e81e50a3a0484091853505ea0bbc2978485095a08d41b48205056e145c15882328a6700040058009002a000c007800700260c94193832906560f1c196832f067a0e2c199801d0042081c10582110436089c0938129047604ac097804103c2076424081c500ee06fc03e806d00de11e416e81e50a6e08b415681b3053a069c0cf828f050e061c0bf817702de059c1328533082e106421c845106e610541078241048e04e409f81450296147c2938539090a0bdc17782e7045e0f84292453980220ccc00e812503c2120403b807d00da11e428e8121024607bc08d835506d20b1426e821904ba055c128821506ca0d9c29184d9015a02fc04d45278012005402081d90a4e0a8c20882ab046a0adc0de451f800e004c00883cd06660074092803703c214740f7811b06960d5429b80b101da03fc05f80f30206025404c80a501b203d429184c10a3e0f841c981fd0a0d14ce000800b0012000c0038013000a0044192832706560af416483c5078e0f241c58333003a0494015821b044e01040f081d909020714029806500b201ac022805100ba11fc16d851d024607bc08d834b06aa14840ad826102c614d429b822d0a5613040f883e10a6612cc18e8539045614a429d829b034a06741468285030a05f40ba816d04de059410f8263092e096c1798219045e0e0c15182ab037a0acc15b8233046a1014204846d0a2914ee199801d007e01040f081d90902071403b808300fa021c036808108f21474091853503620a94155822f05660bbc11984ad07f6101420482050a2914a6000800b0006003c1928327065a0cbc00e81e10902014c02c804508fe0cdc05e8115017e046404a810709960ce429145398002002c0038013000a0cac1e3838b0666007410d822703c2120403b808300fa021c036808108f214840ad826102c614dc1168293052a0694146829b050a0a940c2822f02fa0bbc0ba84ab04de0bcc10f45378002002c0048015000e004c002801106560f141e4838b06660074092802b0436089c02081e103b212040e28077010606fc03e808700da020423c851d03de046c1a583550a42056c1308163087a115421083f307a208c411582ad0a6e0c742088235056e06f415581b1035a069c14a85390a5613040f883af07c214a411482ef051a12ac14282f3030a087c0be817504dd14e6000800b06560e2c10d82270a42056c130816302d605cc0bd8183050614d41d983fd045208cc14582b105260aa40d281af035514de000800b0012001c009801106560f1c1e4838b06660074092821b044e01040f0848100a60164028851d03de046c1a583550a42056c130816302d605cc0bd8183050614d425982370a660aec26081c30a560ecc1fe822904660a2c1588293055206940d781aa8a6b0ccc00e802103c2120403b807d00da01bc23c82dd03ca147409082fd05f21212299c0010016001c009832b078a0f1c1c5802b0436089c290815b04c2058c0f883af07c208a4297822f054a06b40d38533043e09bc0ba817d030a0a14146819d052a0694115829b07a208b2299c0010016000c0028325064e0af4164801d03c21204029806500b201ac022805d08fe0b6c18884968a63001c00983c5078e0fc41f9822b045a0a4c14d81a48a5f0014199801d03c2120403b808300fa021c036808108f20bd418982ef095514b60048015000e004c1e4804103b207140df81b9055a06f411881c308ae0aec11b452b8002002c001800f064a0c9c196832f003a0784240805300b2011423f83370156039c05f80f3012a036426583390a4514a6000800b06560e2c10d82270a42056c130816302d605cc0bd818305060ebc1f08229045e0a2c151829303560692293c009002a001c00983c7079201042288427084208dc118822d05760a640e182a3037a0aaa292c00b000e004c00883cd066600740928035006e0784240805300ee016403e804f00da11e416e851d03de046c1a58355098202ac07380bf01e6025404c80d901ba148c1c6851f09d207f40fd84a88a470ccc00e81e10a3a048409184c906d61312290c0010016000c0078325064e0ca4196832f067a081c1058211024e04a411d812b025e04cc1228137027a050c0a4814f02aa09540a8821702960dcc0a2820f027e090409c82468a3f000400580150006003c0088325064e0cb4197801d024a0784240805300b2011423f83370a3a07bc08d834b06aa0ce419f84cb0826135228ec11f0239) (ReplayFast.packedGroup 2 0xc003801300220c94193832b057e0b241e283c707160ccc00e8021024a00c401a821b044e01040f081d909020714029806500ee0164035807d008a017c036806f08fe11e416d82dd03ca1474090812303de046c1aa852102b609840b1816b02e605ec0c182830a6a14dc116853303ee0ecc1fe839d0452)) (q (ReplayFast.packedGroup 1 0x56c130816302d605cc0bd8183050614d429983b307fa08a4119828b0a3a08c421f84570a6206c40db82b103860adc15d8235082208da28ec0010016) (ReplayFast.packedGroup 0 0x10016002400a800700260cac1e4838b0436089c02081d90a42)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_4 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_4).2 = 0x4001200000000000202008000000081040001010401801241010260 := by rfl
theorem last_4 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4001200000000000202008000000081040001010401801241010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_4 ok_4
set_option maxRecDepth 65536 in
private def pr_5 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x1903b9)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_5 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_5).2 = 0x2000000000000000000000000000000020000 := by rfl
theorem last_5 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_5 ok_5
set_option maxRecDepth 65536 in
private def pr_6 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x2703d5)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_6 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_6).2 = 0x200000000000000000000000000000002000000000000000000 := by rfl
theorem last_6 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200000000000000000000000000000002000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_6 ok_6
set_option maxRecDepth 65536 in
private def pr_7 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xcbc19e838b003a00ac103820b0422086c0938129047604ac0f0848300ca01ac02e853d0456151c14881bb034614a40c9818d030e05fc0bb816f04e2059c10f8265092609740f8825709f605441dc814b041a051411f813f026a04e4123453d8002002c0048003001e001c009800500220af4164833506160c1c1e383c9065a0cbc00e802b03c2120c032806b00ba14740918531037a0f441f883f9045a08c415581b1053606940ce8195031e06240c081790a7a0a8c14c81a30336064c0c6818702fe05dc138821f092a124c1e981f10a8213f427d854307721124265454b800e004c1e383c9007214c40de81ff05ea152c0cd81a30a4e14a40dd82b10a5614b42a38231045a0aac0d882a3053606940ce8195031e06240c081790a4208cc1808535030e063414682290a7e15122a5c0010012000c00782bd05920cd41858307003a00ac0f0848300ca01ac02e81930516063411481870a8a05fc0f88177092609c410f45498022007409281e10a3a048c0f7811b070a0e0426f45298a4e14a40d745478002002c0038013079a0cf41c5852b0a5a14022a2c0010016002400a8003001e001c0098325064e0ca41958335078a1034207832d065e0cf41c5801d040e082c108821b024e04a411d812b0082078427e84fb077210c410684cb046a08fc22483bb026a08dc12382bb02720ad409f81bb028a052c0a8825702ba098c0b2816d02ea05f40c2818b0322150c1158291034615140bf8187031a064c29481af0a4d151600080090006003c15e82c9066a0c2c183801d03c2120c032806b00ba05dc13a82710442087c17684928a870054003801307a20fc428c453f8002002c00480150006003c0028011057a0b2419a830b06120c1c196832f0716005c00e81250056076c0f0848300ca020c035808700ba020428e812303de046c0f884ab09260f4c10f827102ee09f4111839507f2131c05680d101b202fc06b80f3012a025c04f80a90192033c07785410a3214fc27684ef07720f042658441069a0ce4266453f872e14fa2a0c009002a0044206851d024610bc218851a8a7f0004005800f065a0cbc00e812503c214740f7811b089613fc1dc84cb08820d34266453d80020024001800f00220af4164833506160c341838017003a049401581db03c2120c029806500b201ac025805d0a3a048c0f7811b045e0f7c1f6853b04fa088c1ca84c7015a036405f80f3015203bc29e83e503e20f9c249821f04e209cc13b826b0442087417482e1093114f600a801d024a078428e81ef0236143427d844d0862146229dc0010012000c00782bd05920cd41858307003a00ac0f0848300ca01ac02e817704ea05bc138826b043e124c0f885368a730004005800f065a0cbc00b801d03b6078428e8123017603c405f80f3012a036426384c906ba0ce4265451f8a3a0484181851e8a6b000400580090006003c0028011057a0b2419a830b060e0cb41978017003a049401581db03c2120c032806b00ba147409181ef023605fc13d817704ea05bc138826b043e125424982f307a607c411783df0a6a14dc05d80f1017e03cc04a80d9098e13241ae8339099514de092851d03de046c286850b07de0fac11082d3043914d60048003001e0cd41868309003a00c40f0848300a6016402681f70a660e741da83a1043a08a4168828d031a09fc1128305094d14ce00080090006003c15f82c9066a0c2c184801d03c2120c032806b00be1274111452180020024001800f000a004415e82bf05920cd41858309060e0074092802b006200f40f0848300ca01ac02e805f0a3a048c0f7811b04060fec20485210a6605fc13d817704e2087c24a849305e60f4c0f8822f07be101c28580f101e6039428a81f707fe127411145338002002c007832d065e005c00e81db03c214740918187050206341468229080214cc05e8115017e046404a8107098e13241ae8339099514ce000800b0012000c007800700260014192832706520cac19a830d06120f34196832f067a0e2c00e80350076081c10582110436049c094823b025604bc099824503c2120c029808300b2021c026804f0102145c28a8201080e07ec2018405045e0bd425684b105e6087c139816704d6099410e815f059a0b5c1688259042612a412582df027e05140a58251042a102c25382248a63002400a840d081e01040ec81c3056e0aec11a8459046d14be000800b0006003c1928327066a0cb419782070416049c094823b02560dc41b9820d041e090c11f452d80120054206840f008210f422a8235046e0aec15a452b80120054206840f008210fc22b8235046e0aec15a4529800e004c1e283c7079206dc15481b104620fc41f9822b045a0a4c14d81a48a4f001c00983c5078e06ac14c81a5045a0a4c1e8822a8a47002400a800700260f1c1e484270842148c118822d03760aa40d782988a4b002400a800700260f24206840f008206d41578525046a116421f823704620aec15481c3056114960048015000e004c1e4840f0082076415a82b705760ac411b82a908ae08c2291c009002a103420780410872114411a823705760ad2290c009002a000c0078335081a103c00e803f03c2120c0448091011e081425c451f80020024001800f057e0b2419a830b0612007401781e109060194035805f03ea127a28ec11f0239) (ReplayFast.packedGroup 6 0x574131816502da05d40be8185031606440cc81a10352148c290816f04e2059c10f8265092a124c0af825d05e607c4167821907060e141c0853303260a2c0c68229030e1184233845f08e609ec11a822f046e0a7c15d82b50a4a08cc28f8223072a131c06c80f301ce03b426e8419070e0ddc10b820f0982096410481530472053411e8147025a0504098813b0492090a292c0010016001c009832b078e0f241c5821b0a7a0574131816502da05d40be8185031606440cc81a10a4a0abc15082a7052e08c41f9822c8a67002400a800700260f24206840f008214c40de85230336068c2948527037614ac11882ab054608bc23a8469046e08d415d82b48a4300040058009002a000c00780070026001419582bd05920cd4185830707921034207838b003a00c410d804103c2120c032806b00ba14c40de853d02ba098c0b2852303ee14840bb816f04e2059c10f8265092a097417982190a66066c0d185290a4e06ec295823105560a8c117847508d208dc11a82bb056914ce000800b06560e2c10d853d02ba098c0b2816d02ea05f40c2818b03260a2c0c68229030e0ed413d85328a470004005832b071600c410d853d0a4607dc290817702de15240b382648a7b00040058329067a084429e8247027204fc0a2814b02a2055c12b8153042e053429781470492050409d45498002002c0048003001e0014008832b057a0b2419a830b060e0e2c00e812504360784241806500d6017428e812303de046c0ae825d04c608640b28383070215240b68271016203fc0ba821f017e040c0be8495014603ec0c283d305e6062c2a38193051606341148187076a09ec2994547800e004c1e48531037a066c0d185290a4e06ec2958547046214ec15582a3045d14860038013078e0f2429881bd02fe061c0c681930336068c29481bb0a5614b4118822d055606c414d81a5033a0654146818f045206241da827d0a65148e000800b0012000c007800700260014194832b057a0b2419a830b060e0f1c1e4833d07160074108821b03c2120c032806b00ba14c40de853d048e04e409f81450296054429182170a4214e412b821904ba09940b3816f02ee05fc0c3818d0326066c0d18529037614ac2968231045a0aac0d8829b034a06740ca818f031206040bc8273043e0bcc24a45238002002c00480150006003c194832b057a0b2419a830b060e0cf41c58017003a00ac108821b03b60784241806500d6017428e812308720dc4291852f034609240cd813b032605040c68147030e05340bf815302ee055c0b7815d02ce098c132816504ba05b4138821902ea087c1c1854902fa124c06a80ed022206140f880d701e604640c580cb01b2043414584c704520e5427a84fa8a730004005800700260ca419583c5078e0f2419e838b0422086c29881bd0a7a091c09c813f028a052c0a8821704ae0574131816502da05d40be81850316064429c854b04560a440d1852104320974132816702de05dc0bf8187031a064c1498529034a06ec295852d046208b415581b105351486000800b001e0cb41978017003a076c0f0851d02460e0c2a480b101da02fc079809501b2131c264835d0672132a2a5c0010016003c003801306560f1c1e4832d065e0e2c00b801d0436076c0f0851d024614c40de83d107e208b411882ab03620a6c0d2819d032a063c0c4818102f2152c290817702de059c132825d0432152405880ed017e03cc04a80d9098e13241ae833909951486298817f04fa061c111818d0a3e064c0cd81a30a52149c15882a30a4208ca2a5c00100160cac1c5821b0a3a048c298838307f6086412e826502ce05bc0bb817f04fa061c111818d0a3e064c119819b056214a40d145398002002c0048003001e001c009801106520cac15e82c9066a0c2c18383c5078e0f24196832f067a0e2c00b801d024a00ac01782110436076c0f0848300ca01ac02e851d024607bc08d8531037a14f41238139027e05140a5815102aa07d41ca85390706086412e854b04ca08a40b3816f02ee05fc0c3818d0326066c0d185290a4e06ec295852d046208b415581b105460a6c11781a507be067414981950456063c1f68189030205e413b817104e609b410f849303e214dc05d80f101f602fc0798103012a036408084c509f60ce41dc84ca8a7b00040058003001e0c941938335065a0cbc103820b024e04a411d812b025e04d4120823f041e0cec106454b8002002c003801300220c94193832906560f141e383c9065a0cbc19e838b002e007409282070416084410d8127025208ec095812f03b6078428e81ef023614c40de828b0336068c2948527037614ac2968231045a0aac0d882a3053608bc0d283df033a0a4c146822b031a0fb40c3817f02ee14ec0b780f102ce03cc13280d904ba131412b833902a2083c0a58241028a091c09f81388a73000400580070026004419583c707920e2c00b801d024a086c0ed81e10a3a07bc08d8531037a14e426380ad01a2036405f80d701e6025405180a9019e03b407785490432096c131816502da05d40be8185031606442a5853d04520a2c0cd81a30a52149c0dd852b0a5a151c118822d055606c4151829b045e06941ef83ed033a14ec146817f031a061a29ec00100160024001800f000e004c192832706520cac15e82c9066a0c2c18383c5065a)) (q (ReplayFast.packedGroup 3 0xaec15a452780020024001800f000e004c00282bd05920cd41858307079200740f0848300ca01ac02e8531037a14740bb817f030e06340c9819b034614a429381bb0a5608c415582a30a4208bc17984948a43002400a800700260f1c1e4840d081e010429881bd0a4614740bb817f030e06340c9819b034614a40dd852b0a5a08c411682ab03620a6c0d2819d051a08a423b846b046e08d415d82b48a3b00040058009002a000c007800500220c94193832906560af4164833506160c1c206840f065a0cbc19e838b002e0074092802b040e082c108821b024e01040ed81e109060194035805d0a3a048c0f7811b0a7a) (ReplayFast.packedGroup 2 0x800b00120054003801306560f1c1e4840d081e0e2c10d80410a6206f429e85230a3a05dc0bf8187031a064c0cd81a30a5206ec295852d046208b415581b1053606940ce8195051a063c1148189030205e4293821f04e6059c132825d0432119c2398235046e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_7 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_7).2 = 0x4001000000000000200008000000081080000010401800241000220 := by rfl
theorem last_7 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4001000000000000200008000000081080000010401800241000220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_7 ok_7
set_option maxRecDepth 65536 in
private def pr_8 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x6240c0817902e205a4133825d04be099412c816704da054c0b7821d029a05dc1f5814702fe05040c3824d031a084c14684d10452036c1f283b301e603bc27c452d8002002c00480150006003c0038013064a0c9c194832b078e0f24196832f067a0e2c1d383a9083a107c2148423003a081c105820f0422085c10d822d0462049c094823b025604bc120824703c214840de82ab03620a6c0d2819d032a063c0c4818102f205c4295824d0282051c0a6815304b2057c132816704da05bc10e817707d605fc0c3818d051a08a41f283b308be13e42858101020603ea297c0110a3a048c297821907060e14296452f8002002c00480150006003c0038013064a0c9c194832b078e0f24196832f067a0e2c1d383a9083a107c2148423002e007409282070416083c1088217043608b41188127025208ec095812f0482091c09c813f028a052c0a8825703b6078428e81ef023614840de82ab03620a6c0d2819d032a063c0c4818102f205c40b4826704ba097c132825902ce09b40a9816f043a05340bb814702fe05040c3813b031a09241468243045204c41f283b3025a13e411e81010472040c10480f506961302296c00100120054001800f000e004c15f82c9078e0f2420e841f0852108c00e8031045a08c40f0851d024214840de82ab03620a6c0d2819d032a063c0c4852705b614b40b7817702fe09f40c3818d051a08a422f84df0222046408684ff080207dc1da823304460c0c250452d8002002c001800f064a0c9c194832b065a0cbc19e838b074e0ea400b801d024a081c105820f0422085c10d8127025208ec095812f0482091c09c813f028a052c0a8825702ba098c0ed81e10a3a07bc08d816704d6099410e815f07d609640a9814d028e050409d8249048604c4096823d047208241f0834b098203d40828103023203fc08984dd07ba1422292c0010016002400a8003001e001c0098011064a0c9c194832b078a0f1c1e4832d065e0cf41c583a70752107420f84290846005c00e8125040e082c1078211042e086c1168231024e04a411d812b025e09041238139027e05140a5815104ae0574131816502da05d40be8185031606440ed81e10a3a048c0f7811b0a4206f4155819305160634114818702fe05dc0b7816704d6099410e815f04ba0ecc12c821902a60e0c1c28381029a14940a3822f02820a8c09d824d053209240d18243052204c4115812d079608f411c852b04120ebc1a584f90982040408180f48a5700040058003001e004415e832d074a005c00c801d024a00340ed81e10a3a07bc08d81dd0586084c1a784cf01a6036c06b80f30182030c07684bd09ba0dec26945298002002c00480150006003c003801300220c94193832906560f1c1e4832d065e0cf41c583a7075210a4211801d024a081c105820f0422085c10d822d0462049c094823b025604bc1208247027204fc0a2814b02a2095c0ae826302ca05b40ba817d030a062c0c8819903420a5c0f0851d03de046c02e81d100d6071c29480650376120415482cb035e0a8414c822f03460f7c0cd85248a4700040058009002a000c0078007002600140088325064e0ca419582bd078a0f1c1e4832d065e0cf41c583a7075210a42118017003a049401a803f040e082c1078211042e086c1168231024e04a411d812b025e09041238139027e05140a5815104ae0574131816502da05d40be8185031606440cc81a1052e076c0f0851d0242048c0f7811b0a4e0b6c163852300ba022c0e8806b0122071c0328069011a120424382cf05860b2c1a4852903760aa40d782a10532068c0cd8291032608ac0c683cb030e05fc0bb816f02ce09940af825d04b208640a98383070a0e040a68525028e08bc0a084af0956093410281fb0426137c26880ed01e6036a294c009002a10ec22981c1056a0ae411a8411046d149e000800b00060c94193801d03c2120c23f805300b20112291c001057a0b2400e81e1092e148c16780490902016402945258002002c00a8003001e0044192832706520cac196832f067a0e2c1d383a9083a107c00e82070416083c10882170436049c094823b025604bc1208247027204fc0a2814b02a2095c0ae826302ca05b40ba817d030a062c0f0851d0246064c145818d0452061c0bf817702de059c1358265043a09741f283b3043213e41c1838508be043426f81190221148e000800b002a003c0038013064a0cac15e82c9078e106c24b849505aa124228fc0010016002400a8003001e001c0098325064e0ca419583c707920cb4197833d07160e9c1d484290846081c105820f0422085c10d822d0462049c094823b025604bc1208247027204fc0a2814b02a2095c0ae826302ca14840de82ab04e205dc0bf8187031a064c0cd851f0532068a290c009002a10ec229804103b2070c15b82bb046a104411b451f8002002c00480150006003c003801300220c94193832906560f141e3832d065e0cf41c583a70752108c00b801d024a081c105820f0422085c10d822d024e04a411d812b025e09041238139027e05140a5815104ae076c0f0851d024607bc08d81b105460a6c11781a507be06741498195051a08ac0c78229079606240c0817904e6059c132815f04ba096410c815308be0e0c1c2814d09be051c076814101e6093406d821307d2134228ec11f0239) (ReplayFast.packedGroup 6 0x43c081811901fa042c264838d09cd14a6000800b00120054001800f000e004c0088325064e0ca419583c707920cb4197833d07160e9c1d4841d083e10a42118017003a0494103820b041e084410b821b045a08c40938129047604ac0978241048e04e409f81450296054412b815d04c605940ed81e10a3a07bc08d8521037a0aac0d8829b034a06740ca818f031206040bc8523043e09c4139817702ce09ac0bf8265030e057c12e818d04b208641468153070208a40a68147028204ec1248243026204b411e82390a3e08741d9820906960ebc26084f901ea040c080451f8002002c00480150006003c003801300220c94193832906560f141e383c9065a0cbc19e838b074e0ea42148423002e0074092802b007200fc103820b041e084410b821b045a08c40938129047604ac0978241048e04e409f81450296054412b815d04c605940ed81e10a3a048c0f7811b0a4206f415581b1053606940ce8195031e06240c081790a46087c138827302ee059c0bf8265030e057c12e818d04b208640c9815307060e141c08293029a08ac0a383cb028204ec1268249048604c4096823d04720b2c16684810412147c1098083069607fc17a82f1069e021c267808101b603cc07380ed0982137c0f882050959148e000800b00120054001800f000e004c0028011064a0c9c194832b078e0f24196832f067a0e2c1d383a9087610a4211801d024a081c105820f0422085c10d822d0462049c094823b025604bc120824703c214740f7811b0a4206f415581b1053606940ce8195031e06240c0817902e205a4133852307a60c4417982350a52149416582cd0902014c032805900d6011c024804f00a2017c259831d0a5e149c1c083570432084c12f824d04b205040a9814d028d149e000800b00120054001800f000e004c0088325064e0ca419583c5078e0f24196832f067a0e2c1d383a90852108c00b801b003a008c09282070416083c1088217043608b41188127025208ec095812f0482091c09c813f028a052c0a8825702ba098c0b2816d02ea05f40c2818b032206640d0829703b6078428e8121024607bc08d8521037a0aac293822f05420a8c15482990562068c0cd829103260a2c115818d04520f2c0c3817f02ee05bc0b3826502be097412c821902a609441c2814d028e050409d824d0492084c121834f0262133c09680db01ee08f407981030472039c07680fd0412137c26e834b08c2079c1c484c10466085422d832305be0bec24681df0991149e000800b00120054001800f000e004c008832b057e0b241e383c907160ea420e841f0852108c00e8031042e086c116823103c2147409081230a4206f415581b1053606940ce8195031e062429382db0a6208641c2852d0282051c0a6815304b2057c132816702de05dc0bf827d030e06340c9828d033608a40d1845f0532137c0d7811105520464158810d09fe10040fb83b50466088c18184a08a5b00040058009002a000c007800700260044192832706520cac15e82c9078e0f241e6832d065e0cf41c583a70752106c2148423002e0074092802b040e082c1078211042e086c1168231024e04a411d812b025e09041238139027e05140a5815104ae0574131816502da05d40be81850316076c0f0851d024607bc08d8521037a0aac0d8829b034a067429382db02760934124821304860d841a78131099e04b406d823d01e608e407380ed0412137c26e834b08be118c1c484c1045207c4145828d0926066c0c684910346061c170829902fe06bc0bb82a902de0ac40b3823304ca0c8c17f815f0952096416f8251042914c6000800b00120054001800f000e004c0088325064e0ca419583c707920cb4197833d07160e9c1d484290846005c00e8125040e082c1078211042e086c1168231024e04a411d812b025e09041238139027e05140a5815104ae076c0f0851d024607bc08d8521037a0aac0d8829b034a06740ca818f031206040bc817102d2099c12e825f04ca09640b3815302de05340bb814702fe05040c3813b049a06341248213051a090c1b0834f045204c4267812d01b608f4079823901ce08241f1834b098114be000800b00120054001800f000e004c192832706520cac1e383c9065a0cbc19e838b074e0ea42148423040e082c1078211042e086c1168231024e04a411d812b025e0904123851d024614840de82ab03620a6c0d2819d032a063c0c4818102f205c40b4826707060db410c821304be093412c814102a605340a345258002002c00480150006003c003801300220c94193832906560f141e383c9065a0cbc19e838b074e0ea42148423024a081c105820f0422085c10d822d0462049c094823b025604bc12082470a3a048c0f7811b0a4206f415581b1053606940ce8195031e06240c0817902e205a4133852503360a4c0d1822b05320f2c0d782a3055208bc0dd82b107be0ad40e381d30a5e0b0c298838306da0864109825f049a09640a08153029a051a298c0110a3a048c2988219070a14b2298c0010016002400a8003001e001c0098325064e0ca419583c707920cb4197833d07160e9c1d4841d083e10a42118017003a081c105820f0422085c10d822d0462049c094823b025604bc1208247027204fc0a2814b02a2095c0ed81e10a4206f415581b1053606940ce8195031e)) (q (ReplayFast.packedGroup 2 0x52c0a8825702ba098c0b281db03c2147409181ef023614840de82ab03620a6c0d2819d032a063c0c4818102f2148c10f827104e605dc0b3826b02fe09940c3815f04ba063412c821903260a340a98383070a0e041498229029a08ac0a383cb0282093428f821d076614a4161852b04260f641eb84d101ee) (q (ReplayFast.packedGroup 1 0xf141e383c9065a0cbc19e838b074e0ea42148423002e007409282070416083c1088217043608b41188127025208ec095812f0482091c09c813f028a) (ReplayFast.packedGroup 0 0x2002c00480150006003c003801300220c9419383290656))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_8 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_8).2 = 0x8001000000000000200008000000081040000010401801241000220 := by rfl
theorem last_8 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8001000000000000200008000000081040000010401801241000220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_8 ok_8
set_option maxRecDepth 65536 in
private def pr_9 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x183a3001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_9 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_9).2 = 0x8000000000000000000000000000000080000000000000000000000 := by rfl
theorem last_9 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000000000000000000000000080000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_9 ok_9
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
private theorem unit_pin {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have b102 : plus l z d 102 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b48 : plus l z d 48 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 48 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 0) = true ↔ _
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
  have b23 : plus l z d 23 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j9.mpr trivial)
  have b15 : plus l z d 15 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b16 : plus l z d 16 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 16 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j11.mpr trivial)
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j12.mpr trivial)
  have b24 : plus l z d 24 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 24 = true ↔ (∃ i,(z i).2.val=23 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  have b18 : plus l z d 18 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 18 = true ↔ (∃ i,(z i).2.val=17 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 17 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b32 : plus l z d 32 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
  by_cases h_109 : (∃ i,(z i).2.val=44 ∧ (z i).1≠(z 0).1)
  ·
    have b109 : plus l z d 109 = true := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 109 = true ↔ (∃ i,(z i).2.val=44 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 44 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact eq.mpr (h_109)
    by_cases h_45 : (∃ i,(z i).2.val=44 ∧ (z i).1=(z 0).1)
    ·
      have b45 : plus l z d 45 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 45 = true ↔ (∃ i,(z i).2.val=44 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 44 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_45)
      exact peel_all [91,219] _ (Reuse27.last_9 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b45,b109]) rfl
    ·
      have b45 : plus l z d 45 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 45 = true ↔ (∃ i,(z i).2.val=44 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 44 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_45) (eq.mp a))
      exact peel_all [5,9,24,30,33,36,47,48,58,64,90,96,103,135,153,204,219] _ (Reuse27.last_8 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b12,b15,b16,b18,b23,b24,b29,b32,b45,b48,b51,b67,b76,b102,b109]) rfl
  ·
    have b109 : plus l z d 109 = false := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 109 = true ↔ (∃ i,(z i).2.val=44 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 44 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact Bool.eq_false_iff.mpr (fun a => (h_109) (eq.mp a))
    by_cases h_45 : (∃ i,(z i).2.val=44 ∧ (z i).1=(z 0).1)
    ·
      have b45 : plus l z d 45 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 45 = true ↔ (∃ i,(z i).2.val=44 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 44 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_45)
      exact peel_all [5,9,24,30,33,47,48,58,64,91,96,103,135,153,204,218] _ (Reuse27.last_7 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b12,b15,b16,b23,b24,b29,b32,b45,b48,b51,b67,b76,b102,b109]) rfl
    ·
      have b45 : plus l z d 45 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 45 = true ↔ (∃ i,(z i).2.val=44 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 44 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_45) (eq.mp a))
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
          exact peel_all [73,201] _ (Reuse27.last_6 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b36,b100]) rfl
        ·
          have b36 : plus l z d 36 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 36 = true ↔ (∃ i,(z i).2.val=35 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 35 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_36) (eq.mp a))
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
              exact peel_all [17,145] _ (Reuse27.last_5 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b8,b72]) rfl
            ·
              have b8 : plus l z d 8 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 7 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
              exact peel_all [5,6,9,16,24,30,33,36,47,48,58,64,72,90,96,103,135,145,153,201,204,218] _ (Reuse27.last_4 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b15,b16,b18,b23,b24,b29,b32,b36,b45,b48,b51,b67,b72,b76,b100,b102,b109]) rfl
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
              exact peel_all [5,6,9,17,24,30,33,47,48,58,64,72,90,96,103,135,144,153,201,204,218] _ (Reuse27.last_3 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b15,b16,b23,b24,b29,b32,b36,b45,b48,b51,b67,b72,b76,b100,b102,b109]) rfl
            ·
              have b8 : plus l z d 8 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 7 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
              exact peel_all [5,6,9,16,24,30,33,36,47,48,58,64,72,90,96,103,135,144,153,201,204,218] _ (Reuse27.last_2 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b15,b16,b18,b23,b24,b29,b32,b36,b45,b48,b51,b67,b72,b76,b100,b102,b109]) rfl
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
          exact peel_all [5,6,9,24,30,33,47,48,58,64,73,90,96,103,135,153,200,204,218] _ (Reuse27.last_1 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b15,b16,b23,b24,b29,b32,b36,b45,b48,b51,b67,b76,b100,b102,b109]) rfl
        ·
          have b36 : plus l z d 36 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 36 = true ↔ (∃ i,(z i).2.val=35 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 35 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_36) (eq.mp a))
          exact peel_all [5,6,9,24,30,33,36,47,48,58,64,72,90,96,103,135,153,200,204,218] _ (Reuse27.last_0 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b15,b16,b18,b23,b24,b29,b32,b36,b45,b48,b51,b67,b76,b100,b102,b109]) rfl
