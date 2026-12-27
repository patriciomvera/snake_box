import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4588025))) (.fork (.fork (leaf 4522433) (leaf 4440547)) (.fork (leaf 4489617) (leaf 101716973625397)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 83022725570691) (leaf 121506572230805))) (.fork (.fork (leaf 4407807) (leaf 70926889590849)) (.fork (leaf 85214231748627) (leaf 16084282273381965851))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 128108474212521) (.fork (leaf 56007327) (leaf 136902151184565))) (.fork (.fork (leaf 44562194537) (leaf 68723570810925)) (.fork (leaf 442166977231) (leaf 56628540203047)))) (.fork (.fork (.fork (leaf 57842559) (leaf 123709890961621)) (.fork (leaf 4506053) (leaf 62129454243881))) (.fork (.fork (leaf 55597677) (leaf 42548682827)) (.fork (leaf 713101823203087120943374598160) (leaf 1228109365533442170262822191216))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩,⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 28 10 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 5 (by decide)),(carry (bothC h 36 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 107211444477955) (.fork (leaf 1129071441495734758279360872520) (leaf 16404059292234702979))) (.fork (.fork (leaf 139104396091565) (leaf 86322065858587)) (.fork (leaf 140200551768223) (leaf 792339658304644127970357018656)))) (.fork (.fork (leaf 54516201) (.fork (leaf 4588023) (leaf 138005018271867))) (.fork (.fork (leaf 130303738617901) (leaf 121510599237829)) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 10 5 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 41206341687) (.fork (leaf 434381398715) (leaf 141304358904001))) (.fork (.fork (leaf 87421576536091) (leaf 59930162339885)) (.fork (leaf 1010224360840220446634527490072) (leaf 56318661)))) (.fork (.fork (.fork (leaf 103915996946589) (leaf 689)) (.fork (leaf 113811198713999) (leaf 124806583574659))) (.fork (.fork (leaf 475457037097) (leaf 4588029)) (.fork (leaf 54225993848) (leaf 55794309))))) :=
  ⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(monoC true 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 17 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407735) (.fork (leaf 43219853397) (leaf 440421933773))) (.fork (.fork (leaf 138005018599635) (leaf 472101184289)) (.fork (leaf 1074605100974805312646807699506) (leaf 38118957065)))) (.fork (.fork (leaf 4473219) (.fork (leaf 34636831121435) (leaf 4538825))) (.fork (.fork (leaf 120409073868827) (leaf 56728311)) (.fork (leaf 46732801187861) (leaf 4399639))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(incC true 6 13 3 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(incC true 27 55 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bothC h 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(monoC true 22 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 125909316427875) (.fork (leaf 54860307) (leaf 123709085524113))) (.fork (.fork (leaf 137997098901563) (leaf 1247920940039696207939779362936)) (.fork (leaf 139105066770555) (leaf 124807926014083)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 452503003883)) (.fork (leaf 601) (leaf 123709890928797))) (.fork (.fork (leaf 109412615250051) (leaf 52828443)) (.fork (leaf 911196409186092210184163819568) (leaf 4506095))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(monoC true 1 1 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 467537224469) (.fork (leaf 70926621089857) (leaf 85218258280467))) (.fork (.fork (leaf 67627146567755) (leaf 673)) (.fork (leaf 69823350956079) (leaf 54139323)))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 140204444672183)) (.fork (leaf 89618989211651) (leaf 4506029))) (.fork (.fork (leaf 96211495673899) (leaf 1005271996146404660473263865878)) (.fork (leaf 455724622579) (leaf 42817151055))))) :=
  ⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(monoC true 8 4 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 7 (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 35737953542185) (.fork (leaf 123710025097375) (leaf 4506097))) (.fork (.fork (leaf 470893077275) (leaf 67626072629275)) (.fork (leaf 99509627953203) (leaf 136903762026649)))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 4243787)) (.fork (leaf 102815008776219) (leaf 141304358510783))) (.fork (.fork (leaf 4227393) (leaf 4563499)) (.fork (leaf 54696447) (leaf 72020360486915))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4489723) (.fork (leaf 51809779796) (leaf 4588005))) (.fork (.fork (leaf 55450203) (leaf 42334217805837)) (.fork (leaf 42145980485) (leaf 110511187370119)))) (.fork (.fork (leaf 132507057856721) (.fork (leaf 57285435) (leaf 4407727))) (.fork (.fork (leaf 141304224686273) (leaf 16079800114231795843)) (.fork (leaf 4456857) (leaf 56367819))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)) (by decide +kernel)),⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(monoC true 20 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106115691307167) (.fork (leaf 124801751244899) (leaf 54352341))) (.fork (.fork (leaf 476933612333) (leaf 140204578889951)) (.fork (leaf 70927023808577) (leaf 15976165094388424707)))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 106115288719541)) (.fork (leaf 43756789853) (leaf 67624059232283))) (.fork (.fork (leaf 94018647187587) (leaf 53926305)) (.fork (leaf 139104664330421) (leaf 4571523))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(monoC true 9 6 (by decide))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(monoC true 7 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440523) (.fork (leaf 4538779) (leaf 48453926946))) (.fork (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288)) (.fork (leaf 450892194535) (leaf 137996964618299)))) (.fork (.fork (leaf 4424185) (.fork (leaf 1049843277505555235159850156072) (leaf 4571561))) (.fork (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234)) (.fork (leaf 4571585) (leaf 49796268086))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 16 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506083) (.fork (leaf 4538769) (leaf 55220799))) (.fork (.fork (leaf 134702591025205) (leaf 138003407790235)) (.fork (leaf 1020129090227928585098253926428) (leaf 747749031476021552104815771662)))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 85216110829595)) (.fork (leaf 15940131898786537499) (leaf 136905372803241))) (.fork (.fork (leaf 136901614280873) (leaf 44964896879)) (.fork (leaf 139105067245789) (leaf 4587973))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 14 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bothC h 54 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66527500754985) (.fork (leaf 55614063) (leaf 140202833862871))) (.fork (.fork (leaf 53565813) (leaf 52232238784587)) (.fork (leaf 4424177) (leaf 57465681)))) (.fork (.fork (leaf 22541129293831) (.fork (leaf 123709622493337) (leaf 107211712913411))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 1129066605497276867736515969096)) (.fork (leaf 16480603444543774819) (leaf 120407060602907))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(monoC true 26 9 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56548065) (.fork (leaf 1104319288916514748262704726078) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 54663675) (leaf 123709085573265)) (.fork (leaf 72022507954179) (leaf 1252872095844639916863203786938)))) (.fork (.fork (.fork (leaf 4243837) (leaf 1119166711812874212685653246020)) (.fork (leaf 51407077454) (leaf 453979579121))) (.fork (.fork (leaf 623) (leaf 92918464454791)) (.fork (leaf 53205321) (leaf 141304224751841))))) :=
  ⟨⟨⟨(monoC true 21 8 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(incC true 15 31 5 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62125695672361) (.fork (leaf 16516610251866202171) (leaf 1010214688548219814063071363096))) (.fork (.fork (leaf 461496689413) (leaf 106115691372719)) (.fork (leaf 42686259806) (leaf 70927023349823)))) (.fork (.fork (.fork (leaf 444985893593) (leaf 100617059377319)) (.fork (leaf 58203051) (leaf 4391295))) (.fork (.fork (leaf 4473239) (leaf 457201197817)) (.fork (leaf 4522423) (leaf 55528894341157))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(incC true 17 35 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136905641205941) (.fork (leaf 57662313) (leaf 575))) (.fork (.fork (leaf 4530727) (leaf 1134023806189555049689116655690)) (.fork (leaf 140203907735727) (leaf 4440475)))) (.fork (.fork (.fork (leaf 464852542219) (leaf 99515801968661)) (.fork (leaf 48051224604) (leaf 54430859288579))) (.fork (.fork (leaf 127008828317795) (leaf 990414902064898750246514917392)) (.fork (leaf 137997233119323) (leaf 4243795))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),⟨(monoC true 27 10 (by decide)),(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1049843277800734667185862017064) (leaf 140204578660475))) (.fork (.fork (leaf 4522451) (leaf 50601672770)) (.fork (leaf 99516339658901) (leaf 1079557465668652625655670014100)))) (.fork (.fork (leaf 139103322218653) (.fork (leaf 53008689) (leaf 57105189))) (.fork (.fork (leaf 131403384741935) (leaf 141304358969569)) (.fork (leaf 35737416622125) (leaf 85218258542619))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),⟨(monoC true 2 1 (by decide)),(monoC true 24 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68727060930605) (.fork (leaf 15940171481205268579) (leaf 56187573))) (.fork (.fork (leaf 138001260109979) (leaf 45636067449)) (.fork (leaf 443643552467) (leaf 124805644050563)))) (.fork (.fork (.fork (leaf 58022805) (leaf 127007083520135)) (.fork (leaf 53823291506) (leaf 641))) (.fork (.fork (leaf 128106594902153) (leaf 69827109511271)) (.fork (leaf 4588017) (leaf 57613155))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(monoC true 19 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (bothC h 59 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(monoC true 27 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136904298930329) (.fork (leaf 4432411) (leaf 16228415060087103611))) (.fork (.fork (leaf 4506093) (leaf 120406926319643)) (.fork (leaf 464449839883) (leaf 129207986053219)))) (.fork (.fork (leaf 114908697059465) (.fork (leaf 137997098901619) (leaf 72020360519683))) (.fork (.fork (leaf 4588027) (leaf 52212482138)) (.fork (leaf 118208171548823) (leaf 631))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 17, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 44 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 110511187435657) (.fork (leaf 437334549187) (leaf 68727597867061))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 4407711)) (.fork (leaf 4506031) (leaf 141303956250817)))) (.fork (.fork (.fork (leaf 76425118900227) (leaf 18143888236565)) (.fork (leaf 128107132035209) (leaf 16516663028424859803))) (.fork (.fork (leaf 138004481728715) (leaf 105015642808479)) (.fork (leaf 124801482776611) (leaf 1188499817268455153417153937504))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4473335) (.fork (leaf 58399683) (leaf 140204578824383))) (.fork (.fork (leaf 85214097530891) (leaf 70926621089897)) (.fork (leaf 16079734143533146123) (leaf 132506789388457)))) (.fork (.fork (leaf 119307280507029) (.fork (leaf 458543538941) (leaf 136901614297269))) (.fork (.fork (leaf 655) (leaf 67623924883483)) (.fork (leaf 53959077) (leaf 473577759523))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(incC true 28 56 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 99517816021045) (.fork (leaf 583) (leaf 101716972740661))) (.fork (.fork (leaf 83022322917507) (leaf 56908557)) (.fork (leaf 4424129) (leaf 48856629288)))) (.fork (.fork (.fork (leaf 133605897822307) (leaf 55073325)) (.fork (leaf 935920755438411884356153589818) (leaf 4497955))) (.fork (.fork (leaf 4424105) (leaf 58384761)) (.fork (leaf 4555177) (leaf 140204713140347))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 19 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(endC h 59 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4243835) (.fork (leaf 4555201) (leaf 4473315))) (.fork (.fork (leaf 4506001) (leaf 101716973494325)) (.fork (leaf 138003407855771) (leaf 1223161534459014884902752075886)))) (.fork (.fork (.fork (leaf 105015105871919) (leaf 4432411)) (.fork (leaf 85214231748619) (leaf 4506055))) (.fork (.fork (leaf 16079778123998781467) (leaf 136905372803273)) (.fork (leaf 458812007165) (leaf 101716973658265))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 665) (.fork (leaf 35738356211759) (leaf 56628003266567))) (.fork (.fork (leaf 473846227747) (leaf 72022508199939)) (.fork (leaf 1059748007188411278803332268172) (leaf 4424149)))) (.fork (.fork (.fork (leaf 52883652708) (leaf 455456154355)) (.fork (leaf 635) (leaf 35737953558581))) (.fork (.fork (leaf 68727329169461) (leaf 1228113899115955198964373258352)) (.fork (leaf 57449295) (leaf 123709622493385))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [17, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 16 32 5 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 80823433846787) (.fork (leaf 1129071441495703231432567619656) (leaf 69826572574767))) (.fork (.fork (leaf 16516663028425121947) (leaf 86322065793051)) (.fork (leaf 56531679) (leaf 792339658304644129070137081888)))) (.fork (.fork (leaf 4424161) (.fork (leaf 54532587) (leaf 114912858284177))) (.fork (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068)) (.fork (leaf 1119166712108040132263515553860) (leaf 55401045))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(monoC true 15 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 615) (.fork (leaf 767577834835439090877182820374) (leaf 822053845287203943693542785036))) (.fork (.fork (leaf 141304358772929) (leaf 35737416605737)) (.fork (leaf 102814739554331) (leaf 68726792233005)))) (.fork (.fork (.fork (leaf 16516627844052246619) (leaf 1010224360840251973481320841240)) (.fork (leaf 139100905971885) (leaf 124801482793059))) (.fork (.fork (leaf 5014110) (leaf 54303183)) (.fork (leaf 4407759) (leaf 99517413531813))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 29, 77, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58186665) (.fork (leaf 141304358985975) (leaf 54494462076))) (.fork (.fork (leaf 4407703) (leaf 457066963705)) (.fork (leaf 645) (leaf 29140078370853)))) (.fork (.fork (.fork (leaf 66528440279095) (leaf 138005018599603)) (.fork (leaf 57645927) (leaf 68725718556749))) (.fork (.fork (leaf 569) (leaf 99509627953173)) (.fork (leaf 4497955) (leaf 4587977))))) :=
  ⟨⟨⟨(monoC true 30 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (missingC h 61 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(incC true 17 35 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132507192058031) (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107))) (.fork (.fork (leaf 129208120270947) (leaf 54876693)) (.fork (leaf 132505178546321) (leaf 137997233119347)))) (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 140204578857083)) (.fork (leaf 124808194449539) (leaf 134705812644067))) (.fork (.fork (leaf 98416693764227) (leaf 55253571)) (.fork (leaf 134702322458677) (leaf 4522397))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(incC true 22 44 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(monoC true 12 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57088803) (.fork (leaf 105015105675311) (leaf 4588031))) (.fork (.fork (leaf 85216110796811) (leaf 67627146567723)) (.fork (leaf 16408510665058967587) (leaf 56171187)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 45501833335) (leaf 87420906365063))) (.fork (.fork (leaf 443509318355) (leaf 58006419)) (.fork (leaf 107211175518211) (leaf 4555181))))) :=
  ⟨⟨⟨(monoC true 24 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel)),(monoC true 19 7 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel)),⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 8 16 4 (by decide +kernel)),(monoC true 29 9 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440573) (.fork (leaf 4587989) (leaf 1084509830362490931464203714614))) (.fork (.fork (leaf 639) (leaf 140202833862815)) (.fork (leaf 4342049) (leaf 4530727)))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 955748349207967563039883952259)) (.fork (leaf 16480616639220310139) (leaf 4440557))) (.fork (.fork (leaf 120407194820635) (leaf 45631544647683)) (.fork (leaf 4407743) (leaf 46843117578))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4260161) (.fork (leaf 4588001) (leaf 58384685))) (.fork (.fork (leaf 72022507970563) (leaf 4522491)) (.fork (leaf 1158785629363639204299945443412) (leaf 4358525)))) (.fork (.fork (.fork (leaf 87421443301511) (leaf 454248047345)) (.fork (leaf 629) (leaf 4210999))) (.fork (.fork (leaf 110512261111943) (leaf 67627683438675)) (.fork (leaf 141304224555201) (leaf 4358529))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),(endC h 21 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel)),(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16228362279233740827) (.fork (leaf 138004616012003) (leaf 4473241))) (.fork (.fork (leaf 461765157637) (leaf 140200686117039)) (.fork (leaf 124802288115811) (leaf 1188499817268446144018875940960)))) (.fork (.fork (.fork (leaf 445254361817) (leaf 4407799)) (.fork (leaf 58383297) (leaf 66526426882133))) (.fork (.fork (leaf 85214231765019) (leaf 15971660945005240323)) (.fork (leaf 136905372803301) (leaf 55958169))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 9 19 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel)),(monoC true 18 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 101717107974313) (.fork (leaf 653) (leaf 67624193450011))) (.fork (.fork (leaf 111610833232003) (leaf 53942691)) (.fork (leaf 99513654485013) (leaf 4596271)))) (.fork (.fork (leaf 4571547) (.fork (leaf 56892171) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 129207851311203) (leaf 55056939)) (.fork (leaf 137996964552795) (leaf 4456953))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel)),(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel)),⟨(monoC true 23 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 139105067163771) (leaf 4596271))) (.fork (.fork (leaf 61029942616163) (leaf 4555235)) (.fork (leaf 4571537) (leaf 452368769771)))) (.fork (.fork (.fork (leaf 91819355463811) (leaf 96218475782191)) (.fork (leaf 4210991) (leaf 85218258313243))) (.fork (.fork (leaf 67627280851043) (leaf 15935627749403353115)) (.fork (leaf 132506789159081) (leaf 56138415))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),(incC true 14 28 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel)),(monoC true 19 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136901614280857) (.fork (leaf 671) (leaf 54122937))) (.fork (.fork (leaf 140204444672231) (leaf 473980461859)) (.fork (leaf 74225826193411) (leaf 4440493)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 455590388467) (leaf 53582199))) (.fork (.fork (leaf 4456945) (leaf 470758843163)) (.fork (leaf 1267728283084220674327277207680) (leaf 89620063739907))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(monoC true 8 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel)),⟨(incC true 16 32 6 (by decide +kernel)),(monoC true 5 3 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69826438291503) (.fork (leaf 16476099295160590435) (leaf 87421577486363))) (.fork (.fork (leaf 125909315919971) (leaf 46440415236)) (.fork (leaf 792339655980340863884071403552) (leaf 4522465)))) (.fork (.fork (.fork (leaf 54680061) (leaf 58384669)) (.fork (leaf 72018749874179) (leaf 4407803))) (.fork (.fork (leaf 4268551) (leaf 1119161876109595754168954421316)) (.fork (leaf 4506085) (leaf 55433817))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 11 4 (by decide)),(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 41877512257) (.fork (leaf 110510650499207) (leaf 122606218076311))) (.fork (.fork (leaf 57269049) (leaf 1064700371882249584611865968782)) (.fork (leaf 141304224751809) (leaf 4243739)))) (.fork (.fork (leaf 16512106102483017787) (.fork (leaf 56351433) (leaf 54335955))) (.fork (.fork (leaf 96218610196615) (leaf 476799378221)) (.fork (leaf 96218744414255) (leaf 141304358985919))))) :=
  ⟨⟨⟨(carry (bothC h 31 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel)),⟨(monoC true 20 7 (by decide)),(monoC true 9 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 15976151900248694787) (.fork (leaf 136904835915977) (leaf 4522391))) (.fork (.fork (leaf 55827081) (leaf 43488321625)) (.fork (leaf 136905641074869) (leaf 472369652513)))) (.fork (.fork (.fork (leaf 68725718491165) (leaf 38655893521)) (.fork (leaf 4538755) (leaf 52228882915351))) (.fork (.fork (leaf 132507191861423) (leaf 4489627)) (.fork (leaf 1109271653573446052925511303232) (leaf 48185458718))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 17 8 (by decide)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54431396159491) (.fork (leaf 127008828055651) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 55024167) (leaf 137997233119291)) (.fork (leaf 1247920940039705221737177612408) (leaf 140204578398331)))) (.fork (.fork (.fork (leaf 742796666782183246296282071052) (leaf 117110136316053)) (.fork (leaf 452771472107) (leaf 467805692693))) (.fork (.fork (leaf 141304358969537) (leaf 698225385127853240133640929290)) (.fork (leaf 62129722466349) (leaf 15935667331822084195))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 7 (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 460288582399) (leaf 681))) (.fork (.fork (leaf 123709890961617) (leaf 96217938927759)) (.fork (leaf 124805778268291) (leaf 475322802985)))) (.fork (.fork (.fork (leaf 4522493) (leaf 4235779)) (.fork (leaf 55777923) (leaf 43085619283))) (.fork (.fork (leaf 53746059) (leaf 138005152948451)) (.fork (leaf 4555265) (leaf 136903761928345))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),⟨(incC true 19 38 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440451) (.fork (leaf 4473289) (leaf 16223910910703919227))) (.fork (.fork (leaf 102814740209691) (leaf 56711925)) (.fork (leaf 133606032564323) (leaf 137997098901611)))) (.fork (.fork (leaf 58384695) (.fork (leaf 72022508003331) (leaf 1158778375661147563935220793428))) (.fork (.fork (leaf 4440517) (leaf 66528037642343)) (.fork (leaf 100615582834823) (leaf 4522461))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(endC h 26 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 110512261177481) (.fork (leaf 4243789) (leaf 1228113899115955196763739390064))) (.fork (.fork (leaf 4456863) (leaf 141303956119745)) (.fork (leaf 757673105447744466510940487698) (leaf 80823165411331)))) (.fork (.fork (.fork (leaf 16512158879041675419) (leaf 138004481728683)) (.fork (leaf 4571545) (leaf 56498907))) (.fork (.fork (leaf 124802288148579) (leaf 133)) (.fork (leaf 1188499817268455153417690808416) (leaf 54483429))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 931005867666333557036501631032) (.fork (leaf 478410187567) (leaf 131403384971311))) (.fork (.fork (leaf 140204578693311) (leaf 70926889590897)) (.fork (leaf 85216110813211) (leaf 16084264681195659291)))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 55990941)) (.fork (leaf 106115288703145) (leaf 44025258081))) (.fork (.fork (leaf 35738221977645) (leaf 442032743119)) (.fork (leaf 4440565) (leaf 57826173))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel)),⟨(incC true 31 62 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 134702322065461) (.fork (leaf 91818415939715) (leaf 4456897))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4424081)) (.fork (leaf 451160662759) (leaf 139105066262651)))) (.fork (.fork (.fork (leaf 4522489) (leaf 4456873)) (.fork (leaf 58384765) (leaf 70925010083873))) (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051)) (.fork (leaf 136904298930389) (leaf 89619526868995))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 13 26 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 61 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 62129856700463) (leaf 16512158879041937563))) (.fork (.fork (leaf 817101480593356630685620125706) (leaf 139104127590573)) (.fork (leaf 102814874558491) (leaf 4456929)))) (.fork (.fork (leaf 72020360470531) (.fork (leaf 138004481400955) (leaf 51272843340))) (.fork (.fork (leaf 4440549) (leaf 55417431)) (.fork (leaf 69825364353055) (leaf 41743278143))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 767577834835439091427274178582) (.fork (leaf 1178595087880760525202285363292) (leaf 84122371432583))) (.fork (.fork (leaf 53188935) (leaf 822053845287203942044074016780)) (.fork (leaf 87421577519247) (leaf 57252663)))) (.fork (.fork (.fork (leaf 141304224751857) (leaf 950815326183454880137596502112)) (.fork (leaf 120406925860891) (leaf 119311039013061))) (.fork (.fork (leaf 16512123694669062235) (leaf 1010224359954776731096469012504)) (.fork (leaf 56335047) (leaf 124801751228515))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 5014111) (.fork (leaf 54319569) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 125906229502117) (leaf 476665144109)) (.fork (leaf 141304358985967) (leaf 1124119076801887445271303995462)))) (.fork (.fork (.fork (leaf 54628696190) (leaf 55810695)) (.fork (leaf 4473271) (leaf 440556167885))) (.fork (.fork (leaf 29140078338053) (leaf 139104933028021)) (.fork (leaf 472235418401) (leaf 4440499))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 9 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 27 55 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 51132995575837) (.fork (leaf 38521659407) (leaf 99513654517813))) (.fork (.fork (leaf 4505987) (leaf 4407707)) (.fork (leaf 133606166782051) (leaf 54893079)))) (.fork (.fork (.fork (leaf 132506252353681) (leaf 137997233119339)) (.fork (leaf 1247918824308831417896466317432) (leaf 4243797))) (.fork (.fork (leaf 140204578791547) (leaf 124808731320451)) (.fork (leaf 50467438656) (leaf 128108474425541))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel)),⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 116008879808643) (.fork (leaf 452637237995) (leaf 134702322327605))) (.fork (.fork (leaf 4972590) (leaf 4538781)) (.fork (leaf 467671458581) (leaf 131404458745903)))) (.fork (.fork (leaf 141304358969585) (.fork (leaf 26941189365801) (leaf 136905775325399))) (.fork (.fork (leaf 16404006515675783203) (leaf 460154348287)) (.fork (leaf 138001528610971) (leaf 679))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel)),⟨(incC true 14 28 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 24 49 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 96216999387271) (.fork (leaf 54155709) (leaf 4571565))) (.fork (.fork (leaf 4465183) (leaf 945862961526514563876414799934)) (.fork (leaf 118210990497927) (leaf 53689057392)))) (.fork (.fork (.fork (leaf 455858856691) (leaf 1084492905179650891422031331382)) (.fork (leaf 42951385169) (leaf 66524816023605))) (.fork (.fork (leaf 4555249) (leaf 123709622395033)) (.fork (leaf 4407683) (leaf 4342045))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel)),⟨(monoC true 8 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 16 32 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16476112489837125755) (.fork (leaf 4489709) (leaf 102814740275227))) (.fork (.fork (leaf 56695539) (leaf 127008962797667)) (.fork (leaf 54712833) (leaf 137997233135739)))) (.fork (.fork (leaf 72019286777859) (.fork (leaf 4555259) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 4391293) (leaf 100615985504407)) (.fork (leaf 42280214599) (leaf 4440541))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 22 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 34 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 92919001391241) (.fork (leaf 53385567) (leaf 67627683438643))) (.fork (.fork (leaf 1025081454921766890906921844766) (leaf 141303956250849)) (.fork (leaf 16223858129850556443) (leaf 138004750229731)))) (.fork (.fork (.fork (leaf 4522393) (leaf 140200686117023)) (.fork (leaf 124801482776643) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 478275953455) (leaf 140204578824415)) (.fork (leaf 70927023743041) (leaf 85214097530899))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel)),⟨(monoC true 4 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 31 62 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16084238292916330507) (.fork (leaf 132506789388489) (leaf 55974555))) (.fork (.fork (leaf 101717107974297) (leaf 43891023967)) (.fork (leaf 67623924949019) (leaf 441898509007)))) (.fork (.fork (leaf 1238016210762704572061983604852) (.fork (leaf 57809787) (leaf 39058595863))) (.fork (.fork (leaf 762606125262424593148619816980) (leaf 78624276406403)) (.fork (leaf 140203773255855) (leaf 1109252612881106658073752371264))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel)),⟨(monoC true 28 8 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 133605898084451) (.fork (leaf 990405230067978467210733617168) (leaf 451026428647))) (.fork (.fork (leaf 137996964552763) (leaf 4473337)) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753)))) (.fork (.fork (.fork (leaf 139105067032699) (leaf 124807791796355)) (.fork (leaf 65427989127267) (leaf 50064736314))) (.fork (.fork (leaf 4588003) (leaf 85222151577731)) (.fork (leaf 55237185) (leaf 134702859460661))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 40266702889) (.fork (leaf 4374837) (leaf 139103322218709))) (.fork (.fork (leaf 109411541508227) (leaf 52642485)) (.fork (leaf 4440477) (leaf 57072417)))) (.fork (.fork (.fork (leaf 85216110796819) (leaf 136904835670185)) (.fork (leaf 56154801) (leaf 45099130993))) (.fork (.fork (leaf 35738356146207) (leaf 443375084243)) (.fork (leaf 62127843434573) (leaf 140204444672215))))) :=
  ⟨⟨⟨(carry (bothC h 19 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 6 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57990033) (.fork (leaf 76424849481731) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 4522453) (leaf 53286355050)) (.fork (leaf 55630449) (leaf 5218508)))) (.fork (.fork (.fork (leaf 66524279136309) (leaf 140202833862863)) (.fork (leaf 4489713) (leaf 67626072694811))) (.fork (.fork (leaf 4374835) (leaf 119311307448473)) (.fork (leaf 107212249784323) (leaf 1218209169838954549289179250796))))) :=
  ⟨⟨⟨(monoC true 29 8 (by decide)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨(monoC true 16 7 (by decide)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 87421577420827) (.fork (leaf 127008827564131) (leaf 4538849))) (.fork (.fork (leaf 72019286745091) (leaf 4440571)) (.fork (leaf 454113813233) (leaf 42334217674757)))) (.fork (.fork (leaf 625) (.fork (leaf 767577834835439091427274276902) (leaf 92919001325703))) (.fork (.fork (leaf 141304224686305) (leaf 62126769446957)) (.fork (leaf 16084304263614980227) (leaf 4424089))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 461630923525) (.fork (leaf 445120127705) (leaf 58219437))) (.fork (.fork (leaf 140204578889967) (leaf 15971647750865510403)) (.fork (leaf 457335431929) (leaf 649)))) (.fork (.fork (.fork (leaf 85221748859011) (leaf 30239724216359)) (.fork (leaf 139104664461493) (leaf 577))) (.fork (.fork (leaf 99509359386645) (leaf 4563499)) (.fork (leaf 4522395) (leaf 56875785))))) :=
  ⟨⟨⟨(incC true 20 41 7 (by decide +kernel)),⟨(incC true 9 19 5 (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,⟨(incC true 17 35 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888))) (.fork (.fork (leaf 55040553) (leaf 137996964618331)) (.fork (leaf 1247920940039705221737177874552) (leaf 72018481422339)))) (.fork (.fork (.fork (leaf 138005018534011) (leaf 68727732084829)) (.fork (leaf 134705544192197) (leaf 117110136348821))) (.fork (.fork (leaf 4440501) (leaf 4260209)) (.fork (leaf 12644987756547) (leaf 141304358904033))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62125695688749) (.fork (leaf 86322064891931) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 106115557138605) (leaf 4366867)) (.fork (leaf 46173003905) (leaf 443777786579)))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 58039191)) (.fork (leaf 4555261) (leaf 119311441272983))) (.fork (.fork (leaf 43433863536647) (leaf 643)) (.fork (leaf 53762445) (leaf 54429248413699))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 6 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138005287166179) (.fork (leaf 57629541) (leaf 4465183))) (.fork (.fork (leaf 4506057) (leaf 140203907735783)) (.fork (leaf 120406926254107) (leaf 464584073995)))) (.fork (.fork (leaf 47380054034) (.fork (leaf 4374849) (leaf 125909316690019))) (.fork (.fork (leaf 54843921) (leaf 132506252353737)) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),⟨(monoC true 27 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 12 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384705) (.fork (leaf 141304224768237) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 110512261243017) (leaf 437468783299)) (.fork (leaf 4489631) (leaf 57432909)))) (.fork (.fork (.fork (leaf 4571567) (leaf 141303419248833)) (.fork (leaf 99517815234611) (leaf 89619258433539))) (.fork (.fork (leaf 51129505521691) (leaf 1129071441495734758279226654792)) (.fork (leaf 62129856897071) (leaf 16408563441617887363))))) :=
  ⟨⟨⟨(endC h 31 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132507057823917) (.fork (leaf 87421711769627) (leaf 56515293))) (.fork (.fork (leaf 1105924) (leaf 1188490447982663666200514658400)) (.fork (leaf 54499815) (leaf 123709085573321)))) (.fork (.fork (.fork (leaf 7129) (leaf 1262776220732490710621275799678)) (.fork (leaf 85218258296859) (leaf 16079760531812474907))) (.fork (.fork (leaf 136904835899561) (leaf 458677773053)) (.fork (leaf 106115288703129) (leaf 657))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(limitC h true),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 33538661785629) (.fork (leaf 4473333) (leaf 473711993635))) (.fork (.fork (leaf 138003542139035) (leaf 56924943)) (.fork (leaf 4489665) (leaf 55531042086981)))) (.fork (.fork (.fork (leaf 4407779) (leaf 4456849)) (.fork (leaf 95115071037483) (leaf 140204577906811))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 4555257)) (.fork (leaf 4473257) (leaf 58384767))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4588025))) (.fork (.fork (leaf 4522433) (leaf 4440547)) (.fork (leaf 4489617) (leaf 101716973625397)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 83022725570691) (leaf 121506572230805))) (.fork (.fork (leaf 4407807) (leaf 70926889590849)) (.fork (leaf 85214231748627) (leaf 16084282273381965851))))) (.fork (.fork (.fork (leaf 128108474212521) (.fork (leaf 56007327) (leaf 136902151184565))) (.fork (.fork (leaf 44562194537) (leaf 68723570810925)) (.fork (leaf 442166977231) (leaf 56628540203047)))) (.fork (.fork (.fork (leaf 57842559) (leaf 123709890961621)) (.fork (leaf 4506053) (leaf 62129454243881))) (.fork (.fork (leaf 55597677) (leaf 42548682827)) (.fork (leaf 713101823203087120943374598160) (leaf 1228109365533442170262822191216)))))) (.fork (.fork (.fork (.fork (leaf 107211444477955) (.fork (leaf 1129071441495734758279360872520) (leaf 16404059292234702979))) (.fork (.fork (leaf 139104396091565) (leaf 86322065858587)) (.fork (leaf 140200551768223) (leaf 792339658304644127970357018656)))) (.fork (.fork (leaf 54516201) (.fork (leaf 4588023) (leaf 138005018271867))) (.fork (.fork (leaf 130303738617901) (leaf 121510599237829)) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))))) (.fork (.fork (.fork (leaf 41206341687) (.fork (leaf 434381398715) (leaf 141304358904001))) (.fork (.fork (leaf 87421576536091) (leaf 59930162339885)) (.fork (leaf 1010224360840220446634527490072) (leaf 56318661)))) (.fork (.fork (.fork (leaf 103915996946589) (leaf 689)) (.fork (leaf 113811198713999) (leaf 124806583574659))) (.fork (.fork (leaf 475457037097) (leaf 4588029)) (.fork (leaf 54225993848) (leaf 55794309))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407735) (.fork (leaf 43219853397) (leaf 440421933773))) (.fork (.fork (leaf 138005018599635) (leaf 472101184289)) (.fork (leaf 1074605100974805312646807699506) (leaf 38118957065)))) (.fork (.fork (leaf 4473219) (.fork (leaf 34636831121435) (leaf 4538825))) (.fork (.fork (leaf 120409073868827) (leaf 56728311)) (.fork (leaf 46732801187861) (leaf 4399639))))) (.fork (.fork (.fork (leaf 125909316427875) (.fork (leaf 54860307) (leaf 123709085524113))) (.fork (.fork (leaf 137997098901563) (leaf 1247920940039696207939779362936)) (.fork (leaf 139105066770555) (leaf 124807926014083)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 452503003883)) (.fork (leaf 601) (leaf 123709890928797))) (.fork (.fork (leaf 109412615250051) (leaf 52828443)) (.fork (leaf 911196409186092210184163819568) (leaf 4506095)))))) (.fork (.fork (.fork (.fork (leaf 467537224469) (.fork (leaf 70926621089857) (leaf 85218258280467))) (.fork (.fork (leaf 67627146567755) (leaf 673)) (.fork (leaf 69823350956079) (leaf 54139323)))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 140204444672183)) (.fork (leaf 89618989211651) (leaf 4506029))) (.fork (.fork (leaf 96211495673899) (leaf 1005271996146404660473263865878)) (.fork (leaf 455724622579) (leaf 42817151055))))) (.fork (.fork (.fork (leaf 35737953542185) (.fork (leaf 123710025097375) (leaf 4506097))) (.fork (.fork (leaf 470893077275) (leaf 67626072629275)) (.fork (leaf 99509627953203) (leaf 136903762026649)))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 4243787)) (.fork (leaf 102815008776219) (leaf 141304358510783))) (.fork (.fork (leaf 4227393) (leaf 4563499)) (.fork (leaf 54696447) (leaf 72020360486915)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489723) (.fork (leaf 51809779796) (leaf 4588005))) (.fork (.fork (leaf 55450203) (leaf 42334217805837)) (.fork (leaf 42145980485) (leaf 110511187370119)))) (.fork (.fork (leaf 132507057856721) (.fork (leaf 57285435) (leaf 4407727))) (.fork (.fork (leaf 141304224686273) (leaf 16079800114231795843)) (.fork (leaf 4456857) (leaf 56367819))))) (.fork (.fork (.fork (leaf 106115691307167) (.fork (leaf 124801751244899) (leaf 54352341))) (.fork (.fork (leaf 476933612333) (leaf 140204578889951)) (.fork (leaf 70927023808577) (leaf 15976165094388424707)))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 106115288719541)) (.fork (leaf 43756789853) (leaf 67624059232283))) (.fork (.fork (leaf 94018647187587) (leaf 53926305)) (.fork (leaf 139104664330421) (leaf 4571523)))))) (.fork (.fork (.fork (.fork (leaf 4440523) (.fork (leaf 4538779) (leaf 48453926946))) (.fork (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288)) (.fork (leaf 450892194535) (leaf 137996964618299)))) (.fork (.fork (leaf 4424185) (.fork (leaf 1049843277505555235159850156072) (leaf 4571561))) (.fork (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234)) (.fork (leaf 4571585) (leaf 49796268086))))) (.fork (.fork (.fork (leaf 4506083) (.fork (leaf 4538769) (leaf 55220799))) (.fork (.fork (leaf 134702591025205) (leaf 138003407790235)) (.fork (leaf 1020129090227928585098253926428) (leaf 747749031476021552104815771662)))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 85216110829595)) (.fork (leaf 15940131898786537499) (leaf 136905372803241))) (.fork (.fork (leaf 136901614280873) (leaf 44964896879)) (.fork (leaf 139105067245789) (leaf 4587973))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66527500754985) (.fork (leaf 55614063) (leaf 140202833862871))) (.fork (.fork (leaf 53565813) (leaf 52232238784587)) (.fork (leaf 4424177) (leaf 57465681)))) (.fork (.fork (leaf 22541129293831) (.fork (leaf 123709622493337) (leaf 107211712913411))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 1129066605497276867736515969096)) (.fork (leaf 16480603444543774819) (leaf 120407060602907))))) (.fork (.fork (.fork (leaf 56548065) (.fork (leaf 1104319288916514748262704726078) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 54663675) (leaf 123709085573265)) (.fork (leaf 72022507954179) (leaf 1252872095844639916863203786938)))) (.fork (.fork (.fork (leaf 4243837) (leaf 1119166711812874212685653246020)) (.fork (leaf 51407077454) (leaf 453979579121))) (.fork (.fork (leaf 623) (leaf 92918464454791)) (.fork (leaf 53205321) (leaf 141304224751841)))))) (.fork (.fork (.fork (.fork (leaf 62125695672361) (.fork (leaf 16516610251866202171) (leaf 1010214688548219814063071363096))) (.fork (.fork (leaf 461496689413) (leaf 106115691372719)) (.fork (leaf 42686259806) (leaf 70927023349823)))) (.fork (.fork (.fork (leaf 444985893593) (leaf 100617059377319)) (.fork (leaf 58203051) (leaf 4391295))) (.fork (.fork (leaf 4473239) (leaf 457201197817)) (.fork (leaf 4522423) (leaf 55528894341157))))) (.fork (.fork (.fork (leaf 136905641205941) (.fork (leaf 57662313) (leaf 575))) (.fork (.fork (leaf 4530727) (leaf 1134023806189555049689116655690)) (.fork (leaf 140203907735727) (leaf 4440475)))) (.fork (.fork (.fork (leaf 464852542219) (leaf 99515801968661)) (.fork (leaf 48051224604) (leaf 54430859288579))) (.fork (.fork (leaf 127008828317795) (leaf 990414902064898750246514917392)) (.fork (leaf 137997233119323) (leaf 4243795))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1049843277800734667185862017064) (leaf 140204578660475))) (.fork (.fork (leaf 4522451) (leaf 50601672770)) (.fork (leaf 99516339658901) (leaf 1079557465668652625655670014100)))) (.fork (.fork (leaf 139103322218653) (.fork (leaf 53008689) (leaf 57105189))) (.fork (.fork (leaf 131403384741935) (leaf 141304358969569)) (.fork (leaf 35737416622125) (leaf 85218258542619))))) (.fork (.fork (.fork (leaf 68727060930605) (.fork (leaf 15940171481205268579) (leaf 56187573))) (.fork (.fork (leaf 138001260109979) (leaf 45636067449)) (.fork (leaf 443643552467) (leaf 124805644050563)))) (.fork (.fork (.fork (leaf 58022805) (leaf 127007083520135)) (.fork (leaf 53823291506) (leaf 641))) (.fork (.fork (leaf 128106594902153) (leaf 69827109511271)) (.fork (leaf 4588017) (leaf 57613155)))))) (.fork (.fork (.fork (.fork (leaf 136904298930329) (.fork (leaf 4432411) (leaf 16228415060087103611))) (.fork (.fork (leaf 4506093) (leaf 120406926319643)) (.fork (leaf 464449839883) (leaf 129207986053219)))) (.fork (.fork (leaf 114908697059465) (.fork (leaf 137997098901619) (leaf 72020360519683))) (.fork (.fork (leaf 4588027) (leaf 52212482138)) (.fork (leaf 118208171548823) (leaf 631))))) (.fork (.fork (.fork (leaf 110511187435657) (.fork (leaf 437334549187) (leaf 68727597867061))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 4407711)) (.fork (leaf 4506031) (leaf 141303956250817)))) (.fork (.fork (.fork (leaf 76425118900227) (leaf 18143888236565)) (.fork (leaf 128107132035209) (leaf 16516663028424859803))) (.fork (.fork (leaf 138004481728715) (leaf 105015642808479)) (.fork (leaf 124801482776611) (leaf 1188499817268455153417153937504))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473335) (.fork (leaf 58399683) (leaf 140204578824383))) (.fork (.fork (leaf 85214097530891) (leaf 70926621089897)) (.fork (leaf 16079734143533146123) (leaf 132506789388457)))) (.fork (.fork (leaf 119307280507029) (.fork (leaf 458543538941) (leaf 136901614297269))) (.fork (.fork (leaf 655) (leaf 67623924883483)) (.fork (leaf 53959077) (leaf 473577759523))))) (.fork (.fork (.fork (leaf 99517816021045) (.fork (leaf 583) (leaf 101716972740661))) (.fork (.fork (leaf 83022322917507) (leaf 56908557)) (.fork (leaf 4424129) (leaf 48856629288)))) (.fork (.fork (.fork (leaf 133605897822307) (leaf 55073325)) (.fork (leaf 935920755438411884356153589818) (leaf 4497955))) (.fork (.fork (leaf 4424105) (leaf 58384761)) (.fork (leaf 4555177) (leaf 140204713140347)))))) (.fork (.fork (.fork (.fork (leaf 4243835) (.fork (leaf 4555201) (leaf 4473315))) (.fork (.fork (leaf 4506001) (leaf 101716973494325)) (.fork (leaf 138003407855771) (leaf 1223161534459014884902752075886)))) (.fork (.fork (.fork (leaf 105015105871919) (leaf 4432411)) (.fork (leaf 85214231748619) (leaf 4506055))) (.fork (.fork (leaf 16079778123998781467) (leaf 136905372803273)) (.fork (leaf 458812007165) (leaf 101716973658265))))) (.fork (.fork (.fork (leaf 665) (.fork (leaf 35738356211759) (leaf 56628003266567))) (.fork (.fork (leaf 473846227747) (leaf 72022508199939)) (.fork (leaf 1059748007188411278803332268172) (leaf 4424149)))) (.fork (.fork (.fork (leaf 52883652708) (leaf 455456154355)) (.fork (leaf 635) (leaf 35737953558581))) (.fork (.fork (leaf 68727329169461) (leaf 1228113899115955198964373258352)) (.fork (leaf 57449295) (leaf 123709622493385)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 80823433846787) (.fork (leaf 1129071441495703231432567619656) (leaf 69826572574767))) (.fork (.fork (leaf 16516663028425121947) (leaf 86322065793051)) (.fork (leaf 56531679) (leaf 792339658304644129070137081888)))) (.fork (.fork (leaf 4424161) (.fork (leaf 54532587) (leaf 114912858284177))) (.fork (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068)) (.fork (leaf 1119166712108040132263515553860) (leaf 55401045))))) (.fork (.fork (.fork (leaf 615) (.fork (leaf 767577834835439090877182820374) (leaf 822053845287203943693542785036))) (.fork (.fork (leaf 141304358772929) (leaf 35737416605737)) (.fork (leaf 102814739554331) (leaf 68726792233005)))) (.fork (.fork (.fork (leaf 16516627844052246619) (leaf 1010224360840251973481320841240)) (.fork (leaf 139100905971885) (leaf 124801482793059))) (.fork (.fork (leaf 5014110) (leaf 54303183)) (.fork (leaf 4407759) (leaf 99517413531813)))))) (.fork (.fork (.fork (.fork (leaf 58186665) (.fork (leaf 141304358985975) (leaf 54494462076))) (.fork (.fork (leaf 4407703) (leaf 457066963705)) (.fork (leaf 645) (leaf 29140078370853)))) (.fork (.fork (.fork (leaf 66528440279095) (leaf 138005018599603)) (.fork (leaf 57645927) (leaf 68725718556749))) (.fork (.fork (leaf 569) (leaf 99509627953173)) (.fork (leaf 4497955) (leaf 4587977))))) (.fork (.fork (.fork (leaf 132507192058031) (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107))) (.fork (.fork (leaf 129208120270947) (leaf 54876693)) (.fork (leaf 132505178546321) (leaf 137997233119347)))) (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 140204578857083)) (.fork (leaf 124808194449539) (leaf 134705812644067))) (.fork (.fork (leaf 98416693764227) (leaf 55253571)) (.fork (leaf 134702322458677) (leaf 4522397))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57088803) (.fork (leaf 105015105675311) (leaf 4588031))) (.fork (.fork (leaf 85216110796811) (leaf 67627146567723)) (.fork (leaf 16408510665058967587) (leaf 56171187)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 45501833335) (leaf 87420906365063))) (.fork (.fork (leaf 443509318355) (leaf 58006419)) (.fork (leaf 107211175518211) (leaf 4555181))))) (.fork (.fork (.fork (leaf 4440573) (.fork (leaf 4587989) (leaf 1084509830362490931464203714614))) (.fork (.fork (leaf 639) (leaf 140202833862815)) (.fork (leaf 4342049) (leaf 4530727)))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 955748349207967563039883952259)) (.fork (leaf 16480616639220310139) (leaf 4440557))) (.fork (.fork (leaf 120407194820635) (leaf 45631544647683)) (.fork (leaf 4407743) (leaf 46843117578)))))) (.fork (.fork (.fork (.fork (leaf 4260161) (.fork (leaf 4588001) (leaf 58384685))) (.fork (.fork (leaf 72022507970563) (leaf 4522491)) (.fork (leaf 1158785629363639204299945443412) (leaf 4358525)))) (.fork (.fork (.fork (leaf 87421443301511) (leaf 454248047345)) (.fork (leaf 629) (leaf 4210999))) (.fork (.fork (leaf 110512261111943) (leaf 67627683438675)) (.fork (leaf 141304224555201) (leaf 4358529))))) (.fork (.fork (.fork (leaf 16228362279233740827) (.fork (leaf 138004616012003) (leaf 4473241))) (.fork (.fork (leaf 461765157637) (leaf 140200686117039)) (.fork (leaf 124802288115811) (leaf 1188499817268446144018875940960)))) (.fork (.fork (.fork (leaf 445254361817) (leaf 4407799)) (.fork (leaf 58383297) (leaf 66526426882133))) (.fork (.fork (leaf 85214231765019) (leaf 15971660945005240323)) (.fork (leaf 136905372803301) (leaf 55958169)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101717107974313) (.fork (leaf 653) (leaf 67624193450011))) (.fork (.fork (leaf 111610833232003) (leaf 53942691)) (.fork (leaf 99513654485013) (leaf 4596271)))) (.fork (.fork (leaf 4571547) (.fork (leaf 56892171) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 129207851311203) (leaf 55056939)) (.fork (leaf 137996964552795) (leaf 4456953))))) (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 139105067163771) (leaf 4596271))) (.fork (.fork (leaf 61029942616163) (leaf 4555235)) (.fork (leaf 4571537) (leaf 452368769771)))) (.fork (.fork (.fork (leaf 91819355463811) (leaf 96218475782191)) (.fork (leaf 4210991) (leaf 85218258313243))) (.fork (.fork (leaf 67627280851043) (leaf 15935627749403353115)) (.fork (leaf 132506789159081) (leaf 56138415)))))) (.fork (.fork (.fork (.fork (leaf 136901614280857) (.fork (leaf 671) (leaf 54122937))) (.fork (.fork (leaf 140204444672231) (leaf 473980461859)) (.fork (leaf 74225826193411) (leaf 4440493)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 455590388467) (leaf 53582199))) (.fork (.fork (leaf 4456945) (leaf 470758843163)) (.fork (leaf 1267728283084220674327277207680) (leaf 89620063739907))))) (.fork (.fork (.fork (leaf 69826438291503) (.fork (leaf 16476099295160590435) (leaf 87421577486363))) (.fork (.fork (leaf 125909315919971) (leaf 46440415236)) (.fork (leaf 792339655980340863884071403552) (leaf 4522465)))) (.fork (.fork (.fork (leaf 54680061) (leaf 58384669)) (.fork (leaf 72018749874179) (leaf 4407803))) (.fork (.fork (leaf 4268551) (leaf 1119161876109595754168954421316)) (.fork (leaf 4506085) (leaf 55433817))))))) (.fork (.fork (.fork (.fork (.fork (leaf 41877512257) (.fork (leaf 110510650499207) (leaf 122606218076311))) (.fork (.fork (leaf 57269049) (leaf 1064700371882249584611865968782)) (.fork (leaf 141304224751809) (leaf 4243739)))) (.fork (.fork (leaf 16512106102483017787) (.fork (leaf 56351433) (leaf 54335955))) (.fork (.fork (leaf 96218610196615) (leaf 476799378221)) (.fork (leaf 96218744414255) (leaf 141304358985919))))) (.fork (.fork (.fork (leaf 15976151900248694787) (.fork (leaf 136904835915977) (leaf 4522391))) (.fork (.fork (leaf 55827081) (leaf 43488321625)) (.fork (leaf 136905641074869) (leaf 472369652513)))) (.fork (.fork (.fork (leaf 68725718491165) (leaf 38655893521)) (.fork (leaf 4538755) (leaf 52228882915351))) (.fork (.fork (leaf 132507191861423) (leaf 4489627)) (.fork (leaf 1109271653573446052925511303232) (leaf 48185458718)))))) (.fork (.fork (.fork (.fork (leaf 54431396159491) (.fork (leaf 127008828055651) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 55024167) (leaf 137997233119291)) (.fork (leaf 1247920940039705221737177612408) (leaf 140204578398331)))) (.fork (.fork (.fork (leaf 742796666782183246296282071052) (leaf 117110136316053)) (.fork (leaf 452771472107) (leaf 467805692693))) (.fork (.fork (leaf 141304358969537) (leaf 698225385127853240133640929290)) (.fork (leaf 62129722466349) (leaf 15935667331822084195))))) (.fork (.fork (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 460288582399) (leaf 681))) (.fork (.fork (leaf 123709890961617) (leaf 96217938927759)) (.fork (leaf 124805778268291) (leaf 475322802985)))) (.fork (.fork (.fork (leaf 4522493) (leaf 4235779)) (.fork (leaf 55777923) (leaf 43085619283))) (.fork (.fork (leaf 53746059) (leaf 138005152948451)) (.fork (leaf 4555265) (leaf 136903761928345)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440451) (.fork (leaf 4473289) (leaf 16223910910703919227))) (.fork (.fork (leaf 102814740209691) (leaf 56711925)) (.fork (leaf 133606032564323) (leaf 137997098901611)))) (.fork (.fork (leaf 58384695) (.fork (leaf 72022508003331) (leaf 1158778375661147563935220793428))) (.fork (.fork (leaf 4440517) (leaf 66528037642343)) (.fork (leaf 100615582834823) (leaf 4522461))))) (.fork (.fork (.fork (leaf 110512261177481) (.fork (leaf 4243789) (leaf 1228113899115955196763739390064))) (.fork (.fork (leaf 4456863) (leaf 141303956119745)) (.fork (leaf 757673105447744466510940487698) (leaf 80823165411331)))) (.fork (.fork (.fork (leaf 16512158879041675419) (leaf 138004481728683)) (.fork (leaf 4571545) (leaf 56498907))) (.fork (.fork (leaf 124802288148579) (leaf 133)) (.fork (leaf 1188499817268455153417690808416) (leaf 54483429)))))) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501631032) (.fork (leaf 478410187567) (leaf 131403384971311))) (.fork (.fork (leaf 140204578693311) (leaf 70926889590897)) (.fork (leaf 85216110813211) (leaf 16084264681195659291)))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 55990941)) (.fork (leaf 106115288703145) (leaf 44025258081))) (.fork (.fork (leaf 35738221977645) (leaf 442032743119)) (.fork (leaf 4440565) (leaf 57826173))))) (.fork (.fork (.fork (leaf 134702322065461) (.fork (leaf 91818415939715) (leaf 4456897))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4424081)) (.fork (leaf 451160662759) (leaf 139105066262651)))) (.fork (.fork (.fork (leaf 4522489) (leaf 4456873)) (.fork (leaf 58384765) (leaf 70925010083873))) (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051)) (.fork (leaf 136904298930389) (leaf 89619526868995))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 62129856700463) (leaf 16512158879041937563))) (.fork (.fork (leaf 817101480593356630685620125706) (leaf 139104127590573)) (.fork (leaf 102814874558491) (leaf 4456929)))) (.fork (.fork (leaf 72020360470531) (.fork (leaf 138004481400955) (leaf 51272843340))) (.fork (.fork (leaf 4440549) (leaf 55417431)) (.fork (leaf 69825364353055) (leaf 41743278143))))) (.fork (.fork (.fork (leaf 767577834835439091427274178582) (.fork (leaf 1178595087880760525202285363292) (leaf 84122371432583))) (.fork (.fork (leaf 53188935) (leaf 822053845287203942044074016780)) (.fork (leaf 87421577519247) (leaf 57252663)))) (.fork (.fork (.fork (leaf 141304224751857) (leaf 950815326183454880137596502112)) (.fork (leaf 120406925860891) (leaf 119311039013061))) (.fork (.fork (leaf 16512123694669062235) (leaf 1010224359954776731096469012504)) (.fork (leaf 56335047) (leaf 124801751228515)))))) (.fork (.fork (.fork (.fork (leaf 5014111) (.fork (leaf 54319569) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 125906229502117) (leaf 476665144109)) (.fork (leaf 141304358985967) (leaf 1124119076801887445271303995462)))) (.fork (.fork (.fork (leaf 54628696190) (leaf 55810695)) (.fork (leaf 4473271) (leaf 440556167885))) (.fork (.fork (leaf 29140078338053) (leaf 139104933028021)) (.fork (leaf 472235418401) (leaf 4440499))))) (.fork (.fork (.fork (leaf 51132995575837) (.fork (leaf 38521659407) (leaf 99513654517813))) (.fork (.fork (leaf 4505987) (leaf 4407707)) (.fork (leaf 133606166782051) (leaf 54893079)))) (.fork (.fork (.fork (leaf 132506252353681) (leaf 137997233119339)) (.fork (leaf 1247918824308831417896466317432) (leaf 4243797))) (.fork (.fork (leaf 140204578791547) (leaf 124808731320451)) (.fork (leaf 50467438656) (leaf 128108474425541))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116008879808643) (.fork (leaf 452637237995) (leaf 134702322327605))) (.fork (.fork (leaf 4972590) (leaf 4538781)) (.fork (leaf 467671458581) (leaf 131404458745903)))) (.fork (.fork (leaf 141304358969585) (.fork (leaf 26941189365801) (leaf 136905775325399))) (.fork (.fork (leaf 16404006515675783203) (leaf 460154348287)) (.fork (leaf 138001528610971) (leaf 679))))) (.fork (.fork (.fork (leaf 96216999387271) (.fork (leaf 54155709) (leaf 4571565))) (.fork (.fork (leaf 4465183) (leaf 945862961526514563876414799934)) (.fork (leaf 118210990497927) (leaf 53689057392)))) (.fork (.fork (.fork (leaf 455858856691) (leaf 1084492905179650891422031331382)) (.fork (leaf 42951385169) (leaf 66524816023605))) (.fork (.fork (leaf 4555249) (leaf 123709622395033)) (.fork (leaf 4407683) (leaf 4342045)))))) (.fork (.fork (.fork (.fork (leaf 16476112489837125755) (.fork (leaf 4489709) (leaf 102814740275227))) (.fork (.fork (leaf 56695539) (leaf 127008962797667)) (.fork (leaf 54712833) (leaf 137997233135739)))) (.fork (.fork (leaf 72019286777859) (.fork (leaf 4555259) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 4391293) (leaf 100615985504407)) (.fork (leaf 42280214599) (leaf 4440541))))) (.fork (.fork (.fork (leaf 92919001391241) (.fork (leaf 53385567) (leaf 67627683438643))) (.fork (.fork (leaf 1025081454921766890906921844766) (leaf 141303956250849)) (.fork (leaf 16223858129850556443) (leaf 138004750229731)))) (.fork (.fork (.fork (leaf 4522393) (leaf 140200686117023)) (.fork (leaf 124801482776643) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 478275953455) (leaf 140204578824415)) (.fork (leaf 70927023743041) (leaf 85214097530899))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16084238292916330507) (.fork (leaf 132506789388489) (leaf 55974555))) (.fork (.fork (leaf 101717107974297) (leaf 43891023967)) (.fork (leaf 67623924949019) (leaf 441898509007)))) (.fork (.fork (leaf 1238016210762704572061983604852) (.fork (leaf 57809787) (leaf 39058595863))) (.fork (.fork (leaf 762606125262424593148619816980) (leaf 78624276406403)) (.fork (leaf 140203773255855) (leaf 1109252612881106658073752371264))))) (.fork (.fork (.fork (leaf 133605898084451) (.fork (leaf 990405230067978467210733617168) (leaf 451026428647))) (.fork (.fork (leaf 137996964552763) (leaf 4473337)) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753)))) (.fork (.fork (.fork (leaf 139105067032699) (leaf 124807791796355)) (.fork (leaf 65427989127267) (leaf 50064736314))) (.fork (.fork (leaf 4588003) (leaf 85222151577731)) (.fork (leaf 55237185) (leaf 134702859460661)))))) (.fork (.fork (.fork (.fork (leaf 40266702889) (.fork (leaf 4374837) (leaf 139103322218709))) (.fork (.fork (leaf 109411541508227) (leaf 52642485)) (.fork (leaf 4440477) (leaf 57072417)))) (.fork (.fork (.fork (leaf 85216110796819) (leaf 136904835670185)) (.fork (leaf 56154801) (leaf 45099130993))) (.fork (.fork (leaf 35738356146207) (leaf 443375084243)) (.fork (leaf 62127843434573) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 57990033) (.fork (leaf 76424849481731) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 4522453) (leaf 53286355050)) (.fork (leaf 55630449) (leaf 5218508)))) (.fork (.fork (.fork (leaf 66524279136309) (leaf 140202833862863)) (.fork (leaf 4489713) (leaf 67626072694811))) (.fork (.fork (leaf 4374835) (leaf 119311307448473)) (.fork (leaf 107212249784323) (leaf 1218209169838954549289179250796)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 87421577420827) (.fork (leaf 127008827564131) (leaf 4538849))) (.fork (.fork (leaf 72019286745091) (leaf 4440571)) (.fork (leaf 454113813233) (leaf 42334217674757)))) (.fork (.fork (leaf 625) (.fork (leaf 767577834835439091427274276902) (leaf 92919001325703))) (.fork (.fork (leaf 141304224686305) (leaf 62126769446957)) (.fork (leaf 16084304263614980227) (leaf 4424089))))) (.fork (.fork (.fork (leaf 461630923525) (.fork (leaf 445120127705) (leaf 58219437))) (.fork (.fork (leaf 140204578889967) (leaf 15971647750865510403)) (.fork (leaf 457335431929) (leaf 649)))) (.fork (.fork (.fork (leaf 85221748859011) (leaf 30239724216359)) (.fork (leaf 139104664461493) (leaf 577))) (.fork (.fork (leaf 99509359386645) (leaf 4563499)) (.fork (leaf 4522395) (leaf 56875785)))))) (.fork (.fork (.fork (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888))) (.fork (.fork (leaf 55040553) (leaf 137996964618331)) (.fork (leaf 1247920940039705221737177874552) (leaf 72018481422339)))) (.fork (.fork (.fork (leaf 138005018534011) (leaf 68727732084829)) (.fork (leaf 134705544192197) (leaf 117110136348821))) (.fork (.fork (leaf 4440501) (leaf 4260209)) (.fork (leaf 12644987756547) (leaf 141304358904033))))) (.fork (.fork (.fork (leaf 62125695688749) (.fork (leaf 86322064891931) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 106115557138605) (leaf 4366867)) (.fork (leaf 46173003905) (leaf 443777786579)))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 58039191)) (.fork (leaf 4555261) (leaf 119311441272983))) (.fork (.fork (leaf 43433863536647) (leaf 643)) (.fork (leaf 53762445) (leaf 54429248413699))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005287166179) (.fork (leaf 57629541) (leaf 4465183))) (.fork (.fork (leaf 4506057) (leaf 140203907735783)) (.fork (leaf 120406926254107) (leaf 464584073995)))) (.fork (.fork (leaf 47380054034) (.fork (leaf 4374849) (leaf 125909316690019))) (.fork (.fork (leaf 54843921) (leaf 132506252353737)) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522))))) (.fork (.fork (.fork (leaf 58384705) (.fork (leaf 141304224768237) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 110512261243017) (leaf 437468783299)) (.fork (leaf 4489631) (leaf 57432909)))) (.fork (.fork (.fork (leaf 4571567) (leaf 141303419248833)) (.fork (leaf 99517815234611) (leaf 89619258433539))) (.fork (.fork (leaf 51129505521691) (leaf 1129071441495734758279226654792)) (.fork (leaf 62129856897071) (leaf 16408563441617887363)))))) (.fork (.fork (.fork (.fork (leaf 132507057823917) (.fork (leaf 87421711769627) (leaf 56515293))) (.fork (.fork (leaf 1105924) (leaf 1188490447982663666200514658400)) (.fork (leaf 54499815) (leaf 123709085573321)))) (.fork (.fork (.fork (leaf 7129) (leaf 1262776220732490710621275799678)) (.fork (leaf 85218258296859) (leaf 16079760531812474907))) (.fork (.fork (leaf 136904835899561) (leaf 458677773053)) (.fork (leaf 106115288703129) (leaf 657))))) (.fork (.fork (.fork (leaf 33538661785629) (.fork (leaf 4473333) (leaf 473711993635))) (.fork (.fork (leaf 138003542139035) (leaf 56924943)) (.fork (leaf 4489665) (leaf 55531042086981)))) (.fork (.fork (.fork (leaf 4407779) (leaf 4456849)) (.fork (leaf 95115071037483) (leaf 140204577906811))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 4555257)) (.fork (leaf 4473257) (leaf 58384767)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [185757470720,118368613908542942973959,984185451737702101558333459,120139825651574157971477,984185451792022408108281879,120139825651606370488345,61012657446417443157702017767968817,15575365796859955,868114404225655702935146565,65212574134726567180014444449890,127596536662731886695,955101107435453978611821,3961659608259595000986059673711,958347734392426859696240,14383355602767994,65224772192703983350294616576144,127596536630518583447,116292382422731106390168,8451416384296620163979120795,8448998237527640862274719901,8448998237509485726276882590,2520761214370643857659362973193361171407852240965811,8451416384296690532723298485,559878120757257931113495510918467797,65212629745314269452956480934109,126803903128046244071,147384471784,109803245801,78929162243978103665840319288393709218534827495661,8212023098997335974059544822,3822993396831870252159535780087,4476666848432160529054060122360,4476666847251496850742610891001,4476647504438383016675815592186,36775956731,38386766076,38923702525,40534511870,45366939903,49125495040,51273240833,51810177282,52884050179,53420986628,54494859525,55568732422,56105668871,56642605320,57179541769,58253414666,59327287563,59864224012,60401160461,62548906254,64159715599,64696652048,66307461393,66844397842,68992143635,170744811796,968393193505261845844245,971639856491031745892630,1895449268503,1901354979608,1907260625177,8451390126077147916300030253,127989809984170758447,70363060031578063471875343061305,15624128417435977,15575371702440266,1038482444534174224814413,8507328170868614942659023208,8451416384314775299976958323,567325449876820817689173205617578389,303476245283290184458277274,955101557795416715661723,65422842598988617373563435979170,14334971185566115,35977850630873488849076213317991452792426925,1761687081390,65232436786385990002377797505459,120541450677,120540664247,122688147897,150605435322,148996395451,145238757820,147384996285,955102134256169019085246,162678575551,281811264703101614960239757234191733184,281811021314179117142555161706762604993,129132171715,133426352580,114098213317,121467850038112489926,66777630241081226288126799745480,65205003841244140372122434376139,118260847290719539661,121467608145554379219,117432083801528930786,4480886232054729194745616367307785867763,281815159004974887521045105129060307445,4377205961605675264886958593551009681914,4377160529008163085145208951708129006079]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 9826839427172302828138745273907685081234793909989049756477965913243912882780274677952020306624562677288120367299003817609531605842833096920295036718261717770245466807801602794310087630656789270383607752821144079681030417097258372664058111459400356431835042719829388966362690474434740313654874932145378543818617079446350244270724481480770515282155930757967564819506785983004316012233021325152328305499918405281217933854519990723920847521569242844850250613705862930282888420009465905490273647087955852729179333708804367542192847379769696092752208144012709247280048570573671040075730044368664764739314792119155125976228182323082377847737015264930999337311127002889707077011261242907661877161032318927168539588684519994425771027899337723372312535067026009788392092648816213613468058324815280629310411935643634610765058092276848641308273716501932482396478212446934180001508256303202757194094600620676969756616246508775069668777072520026538468519208094605045272120108352206619277693912101218934659992376035825498571252364410962344645039078578114666606373351556023760947604451845550070940318260909283234801701665761122341797117322562175231100570962055621469704360264714778831128411544383343997957501520272177096357289453956994755042725700021603283328656433138712025311412175307391025532846589224117249836488791435274957645074386218310497563359539173972575238388550243403270009805345880980706313545826439071714595689554864115552217361467785986251248861231035929659782106915488876690468013369442715473704509138942944959390745740229008289589011591744876780086027672651634070514904961877560366382474747141275024319606650050391187489022870795689198476947870062770914412588116444216275071791318137630661122807160976071903057466632109800377420418440272369440620925365405478219922229385587704681857624304725275782832180445020184935669853224002579191772629214383213562467077586492402189645872665769313968997399522053408605208269497502169975825513774558294879977392076393881958980453870352284398564750282547226716244164368395854728975435393676458498162060772327426749759828476394127808282526373648834768144677372648877219519981960795520153751378266975765353243437513764491842104801077974692357480132254414958385715383162427903480185419352889754915558099061145050065801659897403772898404153906773837665746641290207296172134860885371763747295158652360019360657064122984675749194197503742781225983905573550088332686270218690016546176363925271166029820013994488214176348256557066991127462973584096472002419912343727944079315182191594323205438507439205506565117402362229272964135798799767068501731640845460711548764039260560272094424689046480094403088890840108903510616143442005565697801831228249005781334436673085299092874231267948703775745978721729460525935101873662766597171906519389589067896913308016659976481348844878654228282078861652894281802092477166208813104675556243198855580254966309564247110442276696335236921621576752320975855383231639198046010711617915075270388729433192429529827222784266371964060372117217135880341808848406054794605637650507610895704674362520317862129323802334235762284341287796498850486867799235086158608940115765028867653049571086419069575133275329900710598)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [121503834853592470019,11010154433925007728296008676029152534385249456906875015694,252573684006177816238196290913606439470,65224772192703406889542313153073,66770408035140174480832569905722,8153984033592630577723019837,567244319581955947308330195986780761,106551312390378831843981,281815158975264327168581929053797487265,148461097634,146850484899,150606221988,17336340923218587946995464734906948987864819886379254256332,1840079803085,4511460428695014610265973698532470788829,328339924373105307060460657119346496230,15324652449207018,1797660381933,1803565961966,15320253865825007,1031704150026294503215862,145237709562,1798198039292,1798735696642,311057201673539447808240220712296157956,150605697797,148997968646,126769088193474859784,1846523040522,1852427899660,121503641340619854605,1834710438670,15223485031093020,25151980588367353846827924534792989,14682453367886623,14682447462109986,281811021314183953288591506789509632803,337644682622688423273093138116352283428,121467801659600868133,36711301405308683740428626824088936677217077,15421421283808055,148459787069,123125328636371276606,15131114779874111,119089606531404501826,126764729727234609987,38682501290526603175637321275183071092642633,4721985020816235739213540194724495856461,3268289863133344097525284803406,70581075010332554258768285504338,1051739546661867618931542,567179788214572678761046820105851742,147386045279,4615343940339763719919879951200,148995609441,122688934754,15025548778312549,5070913132336882697309108835182,127197027064102097775,199394179373058743697148950166381138803,8262800935296587160455746421,546815377375663097516030065100559237,148458738566,14928779943711625,122296565148254540682,135573836684,127161046494980150168,1051739115552189626389401,8536051226968805609590756252,8398524109233535368553403293,8345329897430965788102202270,65661221013495391442298002838431,126372767029025149856,66532747726113773760635432178593,66750630008731279147534376866722,4692738435204877347167925724912043529128,1051738754028333201691570,128386126751916299189,8451413137669663191098037176,1041729071504341245629373,121503834854666343359,126764681347112178624,123918058929422537666,4971874301383395579727426819011,124314230557874656196,8451413137669733559842214853,121936281575574475718,150607008711,127161042247548441544,3367337155829698736964179203017,68800059097207241285037682955211,4736606528769869814110629977566932472787,303082807363423605350829432214898611157,285804384960600707011213509683399037913,36347989618887512621907166960292826,69235813985132034476676201386972,8533844405090736984523903968,1870148244449,285804709538530755002259443106017907682,69235813985132070505473220350948,69907439983678096490954147075046,2341312181351504846707599446925935919961063,271180767299596173712047713839458554856,70581075010332608579074835452908,70581073804653415921418541831149,576414167304310370235277370358830064,15623750214063091,271179793743935201531046476141237638139,4677455882957459206560403396427515007996,145237971965,14981562944295934,35536663516926800410117125085893631]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 263285962326604115289905743828885442263281937750958121267943117328090579409195210492321897042723723572235402719380108376372861038225108304472592814939695681255363585883434866121588448630122884623562399091770474451436845062323614189408816765940382788569341169699999567573086043189220857015575418902801669421431306183047282202889653521996875662102119384681098623982637101409765478478936179299375926790286855868045736690675156131568501244679172298201714418565025286421868939208961491437931974024393439021924651639911561004347333791984254670846114130645016850246093506002452141805390575137652869423673022643948713943192924817816003544027561863958256721329115234209538256021151221902353599026225559047335877972070835115783613031535638322297602768062061631497642716168211644915967906864117277113063814543068204544193329166870350478678328174845415371262446735380647387413461289206069805040779222757103712257488280060199811523357374931147593060041572560827827039074257793705856634426811357415285511155986732526669552677309495921514159425453973582790919184688224066993436507922264413094654320790639316563048008213069310910140180858721532153989648693010719835763682129209239778809091235438171363743156208420570756433132501447166517041737222869294274353231257622629470959631043060358711517126472508370895419820376923912491415850100972244912375217352313847937561786565331902333807331066128005295916204347958892060874733688952900399081097412001344920124487657222408083942273706647441466949259898234753914295524291303096257696243673357265116345410849036024644477440018653497305862866720049186428715631022442638942962825298833852423116069587349557486551561068203728303985163058432808520881779336048993312060081706198429251688536642048706912000457609874037179301202256701585126872968000815362046358221689675385825888491460183949526616682503001446584440538024350778293964915966876486103061495912040633071086526962250781226808263264179576491798258579725089189188075639296810101125183588383630602392736334835722906274202338761444384686340143381483381887177104989933232766493297912111938428574705583992203043994634637903314839367154372856773570215322248090194273885258820461546822800033145166356975243243576564650801099505759319826456240227775616764958500401438830628680668600108382693707664346530709006714936781990048791026797967108858177588860282690779074351390106364467044070512383654314823364136991451877102334525654590569025010347025209121406640396985105599972448244135645871354325730143426021249950916045965151514861665907296716430522404473757581949657922913827394891681812314330455914905759461071970442841954803560367226202721603167027448762826945966176033179968286362206293083550646072075681241639167456054904948284043000575750381768379467079537265017768342045713499304538274753379523193450300921500277611844561831147612386835300940376674882370742265032324860243411549818937138804468743437295781077128858324043297300171354345763424947245275817842717283427368922574574838395918591317955232910502012729583179340429249047918344026197185032798700259396770500535534874201301012126082027936572492722713200656243749599764820404188421179919770138744974861523748434998578133526481235843036539451047738357036967659645026656416660132329224645168472454291524015883761)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [120674974606304744449,69235813991036703948119510979590,2615432446057188704751250910352663596380633772987366651630675873862674,4736615763168766612058005986942802564116,120540926998,65443336313468968690506807743512,133427139609,297762730898501753997618637309108786202,135576196125,69235815202176403069772645078047,69235818830280045900932190639138,549169008486529847832570688017601581,147387618350,14590089022247983,43893531317140859200334999466349617,303082401606292808860307489078749959219,297767761025218769955777777254577214518,15623756119839799,121900248380509000760,4736713942984869075854294350433337349177,54762345530,82949852973047826185738552011429001487106198213692,9278111914186368618124499584678938260579685441,334986226591506927531424716490396046403,82949496030439603338681261477730124660962980271177,148457952340,14827588903343199,1045270882404120682927202,127596536656289436772,534384122227818504825750915727332461,546815377375663098038447621875537013,127596536630517535879,36348613544294975356125141701497993,38050785728366271037101402263578884733768852,66769729827755370673865559741590,1038482426519775446144153,36347989618887512621907166960293019,69927249525980883532012458185885,8449219597717706340391818402,536274031418560285450951631487210664,534159074525792816249172330733999275,7962950731998134565216294063,1798197318848,122296560900822832323,1051739561584473791108292,576495316749756603471949587488773335,4646336825053666954309271387596708222168,116157129663065461979,34400759437766595860423767918941423,1845984662769,1038482372476579113145586,1845986104563,546977864433459540506284932137587959,35340325142442519141772122870164344208483644610198423570934682708116346131,1857798706452,8098360459058013285002155288,1031663868564554741028132,271180036934751020713509114522490377511,1031694024579704590013738,188762951406608727174109169737261258027,133425567020,546983421019207777721798726747526445,2308641085631612934034811810755975228691761,546815377375663097498015666591077688,36843219267795362675362925625846749343094088,65442727014413161053036656825676,212692057483966287548131021742082004305,7932994252207748413214790994,3803107770711970567280909096275,3070233959825051595828614075732,8451637450077511537241462104,14836409692427609,200236474558579816371941751976434034996963867858270,8207659807779973084289296443001086775107261794,91719353473286730510030077270959632188551960040805,69927251863552292394157164565863,8207659807780135383183833690955486638293357929,311059554541992192645243296406311114094,51026462678608655095074229082868519519081174947301046876214675,4437086614293784211702045218222,8615850366308346440286311855,282086765937938688122118509243116900438016838505907,162312513257212798838649047743490408728972515872081660719961532,65442698000193490301936463877568,176337740349609347712040136850739375283680493724944280563193057501312836476515292990185770884534769117200616895171980253987489931107124400517648848350,1936225952415335424331400539232299196525755777981073995627590973559381060866498229861484823348021466611,15859855372498600776329361410398513758900239004720393022134996475374567036858718847984964542257094750279167]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 11995562105406525980832151514553233593293014956703841812234965873602215507678606340732106247916107667267039596443661541588907512062760251484132270417038742033996694465474410503653308866039317542050667799636904179135231278418357515851599567087196282755607618565899203135829118397593891444725726324977307609946365993206687398076624411625728694298866292770680096274057561924371913956715429792104451884941246283244852399949857942807329644280605104165055141156662255009350284010680588974279209447325321145666648318738709391667669826359567562182380250485859690639241448397725227475797028613059911921043840320902538413260572600131833860681156410183602143146708411777490503286251955770576695234426324438878181362010336228514233790966039005280175838819277388989929795736738872620957534831463313896440844285475685808425442184940408132318348138936543838395425048765622550232525455244686022219683814481639813646977381226911542188301344466111311203812272034854605445766255924513417292411926722784028661237613495165110728943651790795285812305837989275773624244661382661608316671267363750396327298299786795656013362480573604498803197754031471020019719550438385308506012119869687476283169261125596641977800416882895034619230391651115301684396929590408891318345914499848444933808227108937437234567430881516987782526887046017500511740236576078232859112746962931126264700662172924295071212235157793452782191377681154121344359742077939045696008105550057721246374744995923204853986540179794957665341738271445127768143100073928900361373411156256182856530925664985506387321655256889610248761175832099409456031551339533252065903702958510637055493958497463680346571490530313069744934003743467208141098230963475150528000171281793088738756151773745748202315332008766063776114625311085219065797478667799596144260937999947412837109777561097032391001778370137706796455138087225504905237464668584184277158864484189927814217924540641318688719595043065179989919653937808238876086769350118276103714604985560692692970790261458740195799079240516450576569741589607745044532156517166320363743599692036566313626951781862601192008974926336391565518528269744601826801918233125221876728276595252923596867023087853680837653109968301615523652216445285939808127853183933604066535103764410429817108893822953499247169383788767078012376445335172913638894759193495378615897046965894173518481981907209497124106089260343432488579244053363435702990103755208712433773166850159423035342103867011131813928646535463294664335964916243808288037115514176351440761137215649152167313731274679185739363635583191998988981168090166382081768375732046015285558467359058246162666328676088822178938394973491310394214231797076066859327594548277281216856629234381540263599950406317777852860966615081996401667681838052612406877895083907649174460690610003812576084484791280226079071258707459084415984919455093735253628593377308470375721926283773152720848451011956563889797060181875377621688949045391153782272214069417537786370053036284313409952303772218994619207821397432232710406767910878118778054004783848284649051098700233337971297245304336816400758413201464667016874)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [568964071288992017102897310799642791210794040882250215420180738052576962363538901026686701824221894514298,961890536075294134081151,4991683760158820886944415487616,21125782202617837275081437944287937717476386367292413613,66769769722307417956628325045939,64551332811331583524060514064058,67225283297370470071189391906497,128386078372599273161,67225283298551061691906803209939,8183255918123063861530695405,8156659550091542019687159534,8203793488227470559649306358,8230389856258992401492842231,8336775328385079768866985723,2463372205931377650703906248199211894749176329770751,15276268031678210,2521466896015238504459447028699569189239158430865158,2472506591164653256699623586803573708080684690675464,8148182900525197617612822294,8318655609919902329097787167,8292059241888380487254251296,8265462873856858645410715425,8238866505825336803567179554,14735224557115173,4575714142308998702820921644838,5358039045545741793034449819432,373572926939855612847598104789332007493302650327950485831642093357,575683032042435236985550651003725306024689804646440786049680753073297486488510117510193914176672022763311,123161357585078851376,147385456433,559878120757249813249022404493907769,281811264752620426343080500554430125884,2480179474760683034263248623775449149475219554015051,4338039321449963725856814864204,4337971620718603565688125331277,4393114347883841830673977110603407398740,274454940333379726998607707,37971137029051781328765050830296924,421294367103650763676086441013646765377083013492206781189237249896,333656836336446390633125414734377621353,123918058931033347947,4912455596463784758257938601836,36348613544293647100473241506715502,303472702211391326654404467,303467979844908465599125368,69235813991036703948121926899577,4480847938865397509985315838712201975674,8451637449356935600889206651,297762730868785148278061427591389943676,40891873363221060489675868710016894,37970849813664483375029323816408959,34400759437766595860423767918647168,36348603640773775629367404450027393,25962752096817538778953089885312899,36348613544294089912409603643021188,25962742118342495460176383590799237,3961659608259324778411347679111,4912437462133768681051288770440,321692972949234104031969997296585807753,3644650234838908665822849800075,332327446071478709594743429250420479884,4991683760158784831759117457293,4991683760158820886948710455182,288462110706147077643479683010251003791,4753961791930654664802058639248,4753999269073784576075503769489,4753999269073820604872522733458,4753999269073820613670763239315,4635142516864261006841076127636,4991675297235325671585865275285,273838817444890227954842297307277170582,275168207789067939686391908570921539479,327010534009101211001715308070612408216,3961620920271913868842934474649,3961659608259595000986596546458,3961659608259595000986596677531,4753999269073820613668615755676,4912455596463820795857493039005,4912455596463820787054957565854,4912455596463820795857494087583,203386325649000752713786837833012025248,3367337155829644687171580991393,24442929023264137740715545895560795287713191842,8451637450077511537240414118,65879098460409618370680248702887,1774036621224,1810011363241,1810548299690,1834173503403,1881960847276,1894310385581,5486784809631421341623958738862,44785719597174923942692205560666031,44461201043516497215909049540089776,44947978874004137306083783570954161,364226483506657303170946981609704626098,45434994447018386152554990564087731,44786076203709068153779755927017396,45435113311025921607346067968169909,44461557650050641426996599906441142,372204610532911740553959383720701826999,38803181887362579871762539768573828396357560,2885697494123683176276423204935830140753849,578212002633638396551788109022762938,38803245693227757678421519636638503999543227,2918428407213271075427887035313955492239292,4736724327786593931330864671223300691901,356253467677403672176368504069425141694,146312173503,146312370112,146312959937,5397653126802873961831221794755,44217812128272677170821682524657605,44217990394058842542234905365321671,44218069622222537542325996582737865,44218049870799285927118155486926795,44218168734806821381909232891008973,139865724878,139865790415,139865987024,139866052561,2836760639152245844196677129530331121489875,42269433000960491897992718200412117,42269789607494636109080268566763479,138791065560,138791327705,145236924378,145238235099,145240070108,43893293574614250444038526504081374,359574185521410097615783656898723420128,43893650181148394655126076870432738,359576944572955039761373216648038553572,150606419941,5556109451831402637018309695463,45515886342906384077954306606962665,45516064608692549449367529447626731,142551848940,2891205817859595998350817066719414035322862,144160364527,43567764709544059176629656340797425,147384408050,147387553779,5437267208060006130627993769973,44542568424457712653901311507503095,148458936312,148459657209,148459722746,148461033467,5476881289317138299424765745149,44867027501375695995801217406474239]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 6720860110934710118966564520903861368764184247717706157377851911175599755869617869781407235480692996347392951111967621707644845216633986395069265977324345019443684456942509886955796390509098553131453049459378136959554619384566988740326055339164280510749207225213543298493831217505265606333461673724858142519946207834163576149734079591805619854774048574184286473872225149531138030836681402969199906827862681443462099223778924542296921129764089326535819904363205926420121248114979977285442096139557257021157283370811489860094122167966680131535693610498755857341934535376936482986208916163078795564025057941227574134186677099672691938123297258830890734199709792732069262100782484651754032072715111449144815730509026749145721761818352954004920845498647975172189392748155058277858145747286277497340376312166681361600281163003501491638537465967587459804918872210723634824492590327999792282199923098357240637695068847890005415380798532905807085048602952595218713488585026853929049654560887557958828768981108428273910902274003057587142759931699424377287430609755084618480235828327185300389803636043995462498808412214905440673078695948415740779400380663116236627827981912376190806702857819253390397683546128909571631318049757633176037641966135219749428653606972372113980749464655689897792860084192760554025621960397155747161852786584307266816365222760485789632260446533339557764303960202938164359684145517043181830733006250092515181028077491622059989589852816128648375708723149032646924126940878249258580353349205825048154791108940211996287160336389551441297341220824361675531822874480918439922961473501846827124886286777806101275205037052828192671788299617246792118207452470212861687979091713856759274582091429905583249038257886104081033508140311770080701543538464990651497167697728951904841677690742846787420341739903545758501427266970835362763560031010153052001326892757340228346313950133279018917164056699468183885532345305698119082249888962615407030325353337251501519885543321591319473687754471841024971026379780740896839234057936129249780409887505204184613384204992776850617825034985163310761909611524529174419315399835865304106110770251503104566752691041845090777761205329602928822846160393858680251799315988919782559803735665446315055418977992930443888585845414180832274315711347555136570512935552353864327989398262134999976585827916647495389575683438171974571193233256846483986425904210371436363587590826580975955877196933405571588053961989898820307374508824865684540766208924951705677876872159125710802637234226781342091864554141858598182085155307722400979308752867553177378000672569032646702655516187004167190234344349714850445910960488194185079323864456221543544550172882218204051877890547287875726887984542852787227689085980717937526211106612230571055510274356298229951220999253683660271417384189427998534078261632658535550131891396282757211541751780668635639907191286402031968602659471437372336565310832490279634127906381355104105589941222862641875506856209786910102465518482969102671958649191693877136769783692452720137904052318015096798546076459747071393347389657016842836168246285965499736901991431135937855100363454910052021652570745187968622186853864488013557804116155349702071872262852553350029607920055316040870944663950602950987764884925883770597598738880020327356596402443806911771481743105859836067964323196425763254600996246446422532369127663839064784539791514711227547899715788877131550952436)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [44867086978116139380684467528079361,148998232066,148998494211,45029286778204909359192795416762373,45029346254945352744076045538367495,45029465118952888198867122942449673,547221897164575450549104420306556938,126332283006326478859,69235813992955435547764557420558,554279670540058541479223159622309904,554279710154139798683449550432213010,123125328637445150740,37207970726086128297308818761047393335089176,36962998660951939142250800645802330245306395,127989809983096887324,8615846824533484254498002973,118693294010553800734,119053577582696929312,123125280256248846370,36957516257243301556302081193734913648597029,36843219267795729181776880734129774940723241,36843219267795768795858137866298572786440237,554523564621892117937061686239762479,554523564621893003380777224298436657,124710789224084609076,125539504332078913590,125539552713275217976,4586521565253371375722615702271308929083,127125013299914676285,127989761602974455870,121467801658526996546,119053577583770802244,120710959421247789127,536106255205041478798066194369845320,7991968198422224904444123210,543245722803021975134784728443492429,120711007801370220624,543652193074331871110774166021544018,36707063117466211323382298278714298566023252,36472992052585609469737219363277668569782360,3049092192575986951805936803254530428999770,2967424424514961720574726897470906058250333,3010980567480841843898038847222172389316704,4476666850645769824497083455586,4476666850645913948481252333668,4476665639506340921022762555494,281816538773390250736671363617672763495,27422946905149826026989548906584170,304413576891686010984105447355374999661,38620203875944978200125131056846959,34401264526975211570229864595396721,34401264526975211570229864594413683,281815159004980933183323050757121480821,34401264523347696187571036261455990,40080557174451331428278888808519801,36186334530543126292360011998664827,36348613544294975356125141701499005,36348613544294975410179333151955071,25962128096456232452716146101065857,25962752021863695240988312292726915,25962752021863695186934120842270853,25962752021862809743218582783793287,26773998937976510772478590708947080,36835133924361464179372770690439306,40729594281769217737377141439010955,32940752769725387986456499514873997,2221506862569480368939064468023699483400335,3005520094411442905564027346306787143686289,3016409130152912936394855333744603726452883,2983763296256173720537629672996855076001941,3005544026357473576047363135114132470995095,3049100169323353699370675084865398802061465,2967408469316297797656129390274429104003228,362234994638955640049776236956856424607,2967429742643968674291387691840130201852066,2967429742644047912125308513112351477242021,2967432401262328468139465179081774431312040,2923826401698396404566079134471789784668331,2989207814126987973786964487987984642775214,3010985885609848797614699641591396532918449,3021877579969678622293605116270857345145012,212681753306747125441132805437084670135,1132580026527031615610719106473673085032632,38972980461336140863850325396647005876913400180068670547794106,10125670902153271891928864926480728108027713723,51427535046832368612803520631548677414194703795435378766780604,536268514478243915729428002826721487,34400878286055439148925267734698200,2447661063330048512720323292452462393105862191323360,2407469768303428076839559611747699690166747995936999,4393631044447306821267556670860109388008,159846166259418120406864645832629209865412164065969762834678,69909253375505328485190044752122,8533844406189608695457749244,271177440578341782070598846770808887550,8262774666142148477591558400,1372732979489838561753314787516520535555443749035060507623659791,576495772311708179106422151288789264,69691375927705657841269740214545,271180036964486970131713954655714941202,36717958135058180939997851072560095790471443,302791629366084795840906126391521210595425753368,65442649639618210278676862441766,1051738321682768973371694,38802234160703069720050854289918312078743867,81963795899049060263582316836150626851599763541182996311447869,10005346179083137239206825704513470441249777844325100296511,1200322533848503397653905543565075848527577961305217347,314843668570594936916512836485870082025596557642,568949567110239497726448377653205323,304754094943555490677361269599514266407952030028,4599149231114205817874425158196218927441,8478009210553279853588748628,2554350861391875654152300898329884454935702467025242,961889959614541830658395,8151553195445514046972729693,69909257002875334939249959606623,8615847119681389467405228384,8378088718297923307643627722587994306024989819449362803825397527156210196324964605721534840019327,68344497162750221343874805242242,36711272116779049321689354387828051072358796,23684758059905810418489893410295223799673428365,2528409028792560293320914531654972092028877904386449,565232676908339335781865885956938157,4481356459755930396146737506885061155254,281816538179117375777390726839764490679,250681390148451862186291525655141008399938740583395044556876502662182123741815813547235781,35977481770104668449321094406041303607515592,7965365337064727123680172491,8534839054684247048303483343,1051739150345100408494545,4736713131391332170481079675160967387602,536331471165347983835383558224058836,36711272116292271491197582010808023988148698,572681550304903623136531133438466532,35536604094595250968443156842617317,35988370805846138451123387977271426370607590,70580908382810644895949970020841,169727697506921728577482443953664668052730726462192124795376,4722649634814009722271933780220228704754,559878120758468183801602772959042040,1393962083591657975272665940582864705296890,9278111914186368618124498699109104339425466879]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 5856870316530047294851851883613483028746187581586413670970987304379307692225323790769401867533104925345522780265894381295640226162637023969084930318728833763521555142268990434617574839738131582890816185569325011714047783830380499366875399628821387643412490568024458993981029087847054527781094706624517681557140865083357177308384162537673582980249280942071301575927314565014957409074169895721045971716651691713718192171163452035290106264766432704292100263699368143931895172371608604809969447888492669659801997768763181476303956285423736050639527158126592006317596409962004610561256404604797289252616971813266132586775432505938071612510192835687744982312818141504815247887382042693070430463886664537890041580566134646615509169201902212716999724256250490970735157454861069308338625844946801360540316928037528739269366081126104349115390318109009180753824131482773625797484279580434059428055639042595079062826866102607855155628683329185214931525975788050153981434208075321164994467058569780140952555817611826896123522195655207337914827132536194109031025643339637296879318538853704386230431551450966769513522609399664736139436008846178384527247402354110692907256996427622664845804623027843495300740314938818280203847251397491321381026558940701333926129087304892863712398056614996584194445861663754321934142819776331920915218783688150999615280047652758878636715429650939822088574377922111444644995379944426661299027415224892675904300328581572681612109042288913097369030447051036953618549495327650762293364724943875887591455647999762739009561296477583355126320559980697096363180589690964912998404193251544139732519790153498705651022762937865935164648311824671787161657231929538639278932393976924822611028771739680066911359905026552493411952728745979471813205189335287519459864575086827482688919708923559776591466000965013251688256865452583224762152745465463723070775713607416261139713686458193900796969544833571523027244433449572583627198764366912998037506167277410072857029939456663195644361087384453642651183573704335369502457277352849746396257963505153586822415567963257292968518634351362448127027307084013664160538841169533695032245729447347482813853349534847377368900990981508902550388639663927558087154998407993105681397507616628631000647154388102466649979557071822837764193039249902156917631456527961462956347345462635568915875175821687080416363370826881003134539630857582550744390518613425622685295474059950586497300285412531063206287127744648745268212901425855971563167212827222327042336161199858762152349784866363276854894114472497944893104636604904337214752484667553550826103870317067163044957317327010771675704288827726660031973045721520856823987929095783600422583395635466656751666690484158924440354290572654079952537604058444191730020313716685140266181623447587649967797121095835732404998323083492001971146634335208960241599825215587520499345526757035652981293314115353757811536082761754548492868464443792233815683194648656332876643768510689679486705275533115744944181322342745243848011332643859978067796919193630545751808313649501556035071550729391291386438370252952851574858857410036308772927750659906070344604674351486872696584481204267359432803214778040118836359081868364121545273596213467338952833038718788237081533561626046963942906530339803497499436310529486706221532069735635652932688555664040570389392786134)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1132580026527031615609833536639751930812928,38944752140164938215969236926339586,1354612163808213540377919031272706220780644414152869779999922693,212686864563100137711684613937781185030,559878120776602071095822210579634701,44866611522087620568610942036580879,297767842768886324823196557418796849680,34401432944848993723449451262188049,44217574414771062262949809348254227,281815159004983351772886099363722730004,8424816769656296485252340245,8478009210553350222332926488,1038482426519775445096987,2528409028792586879828020804264611643439141963799072,8153984328740476376199305761,2464468332159333290649503320223634151472577061689892,2448391814148713963530388027551967080981208395520550,1041729107541934894619176,1048517509358860717890091,69909257002875335211928843459117,2415424210763712664900197061250953437433021700610607,294817087559744044396636871868980779003093817926,576495772315336434556851234006440519,8507248038050211569595914826,65252272841234244872074148289100,38803245693227757678421519348375142498998861,8507248038050141200851737167,38803245693227757678420338630653635521321553,29856974723800044138110248872811090,694494991807790821156140226281227604784756183475165781,4646863663891627600460940204167673256535,124710692467061365336,124710595710038121049,8533844848983537250784549481,123125280257859656299,21268923138627950267276329494016416511377334763762227824,93546855044312939084622027855993794791039600728690,694494991450978897979650256016656112422382399379479155,11419244798079607619054818774003908577789778549,169727697506921505771493571249813424616511027589838822021759,38803181886794910097021160862064380637223553,20721069747036185172961045594690267210692234363556436613,69909260629505039838295317289608,4692071856823952525224060317288225381009,36348613544293647100473243922864786,575683031775436857495436890704347592753495790321102720755099156829917285510732651787613845423801761897108,2221528798401352621378605433870047358229141,11770787054780295238047349498125424816268768449398297074327,6262785655010401446158420822477384387749217715785325763351961292373838228724407,570911811031784087508575155484433080,43392427881978171934916727153709390493282453576003962446289594,37696909303895991200833212904968844457810673,572128871454316045299488251553137787055894354171437447970859022345397943361499479328861056527337428615765330098162725204106042,3442984308876380223987423580378045380753281784708700693654829499646343403987853247294577534,4722653366836945422578571457546304429039,1439851022216050859012171297712841805190815997494363708168738373846463218420801096692915577669753434681543581501664349762645537152783228810710785202428917,3477207079658435132752125236430549442431358188170640912084754710708682394556643196698467327]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2973119284037833627804068433416010870791893056495546400119918324751054193843063762688020840538803250462182612349711390200307120507889518858393325109929987034699775066074662877683919274861529693171130701853336176058353251907495141208137335938091606637372970001532685122077471722770205953063428374639328228337418908851457094520493891692600273235531814030543765972502050893274304829579370130499907420330857164218912864335431190373504054481123905760887383614974622637632124285581137316707072341391324059054771214614879929712093743138756288936604322111914188393276476168535386130196409229140874132897177629799072813388392487311358807774325217342691599230749821762577802084017379410856447248783371996930008397023843719916952318575423362123702962630663290604705470563213925233180763300548410720066450593262074976566132219373503060593924266064671474096495499478008509803805294194247631524034322234543852081804728252521299586548212133535721739511549869228023804451277178403612742753123066619438492819504207457231068343538963051057117800904459430461780436020415631685878399329778107536740088547185635060100231193266358483699596652891436672571913562824687336072556367124619662444442102061839571220957075001537777161289495124636515149293893634139363902322905256894013725610488096046875462373407669238990799159452883744925761485508635128076525777919320684349456869333604255086730848515571441700610567084045288837542685475467749520230452294348285941847145797635162388623362159098780253101562247889858336350204097434268863180075290280796956432230604299449512174632425127889037438187856553653692201665624470087968899039420708354277655277251692510327258094447156394707008081261750704272740181669865079694076391989701682042522652830869727670916785425174170772343548724212048293476241031946856893669881423502942345506266303067880241215391124729245760353245319509739487752761895014925565955239795794788995130750154171253174755638082244033354789188618675112587239528179809140627360141964770944164150341772991567390343631480716279127140477797802480888549115866639602990985396991036853162016847826758348215202042234345140788606510426485574329726972282055124314511657750487165824243684018245938362751494072487776570555990473308664591268888201942562309215009776323332280774383860051211465962712780191588514593820320585609712616775802582276686276892191609986798770026281316409670695622659737625074875085133188026538709100892919487710018004908193671084871416695351716214236721779909162437592442484089822972854724559685933104604039734237058363770494659818776616912039613587657323514078288603867063316177145912990454358154653430911181360627879544876645469056664193643514449558753996011528998750677558681117092926201792304794756091014976910705469677663657575582790735491823103315632926929778945773869912777753795895917797600165832837482629989374888917910733296159668332980535082432884814544751093698439676391473932665620856708761907695377250829421310362044171928012884251554744084986710986600)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [570911811031784087796875900380323283,8524415509204765275924828574275816485785334320386742448227834339034696453715378925206954403657898466952478717651295729,570911811031785120832558426624695794,2513356830341779156663386094637692055063538621586932,297767842669851121237554199064190033397,570911811031785120832488057880518136,297762730898504172587145648315885952505,570911811031784087796805531636145660,5296927231686788566274014545130545668140666480254627094014,11391546198046572254927316923641469739864920299346082897072880721407]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 338142025809290884636291587041051297978543458736459363935805774807576808020926135907389422182633340830283061538917754693158524718720958483497421212356505473902155814989596526917847065627423613931299737526105901910739097943907480338083586158492603866928179428936626789892536870546585938102791862430818380535848323964291387776008658056130183364502275009117538718170266077824584085507952170772145084183765836454440081417149210578588363767576417647655430632856054841679672504451036198775662494077788177980717315274273149918150923971011216723775111029280970264408258207306643825803813322147869353246823602270439893357234285026979122350208160300417438012869150996960454801767842979306030102780589884455312172696324174413708103425652278064247771587112036927734863901170053170277761673988260602694810266870501832808464770632799212963954855733614848179473279856498675177471737631716253224635325015662686386219195837829830527245227446443287894600009806975036161600972696744058664957069549296941166078516721049971300793818426373514823072883699940200906009004636655976178385758432623695508504402497370838075219844587811407709315589585760425162054404141519503201689235502331704330413052057379526224328147426481361921866478969079531496665401682298200675782059079800890282035551968541121416023373132738363268061842555133904699320304771599770466773359633691964254103042984652343615052630482178276261978156089307150039458634349316259072041972823594029068328803055064244034570175708828099288027642113875995776779979255409911288026383290190686718425383897088345206455918110475081657856497587050374005350973885916811574604062742566665634820287113357842510931622626650767672812456230040719347686433470807726952045924476607071012002986508405995776040350775226722782129653908833042575301280505841109793758340362343582413235505839912459507794077455281575611820338385207557138591321311185578447720017429534466520259399677763587327270454855250432943923041976996472319658553757722413268838913828967333999897300518213358013121012926298938372103064226010978930238405517582537877379830535766272940700961188471550338054850105352790276724816677270274304048344931045079729521124787300300749328365238060396234147116489475377157842517320425284433295189406723484210970598462824677846205133399923583640502739089364001321414057015241090455191842353368263673475067003289897012332229161513587722078936001113158482443827334835039162777792676338655136471791106557475005931101659657838427632374863365462726214987676699455494071912417602138266241516920373146846739074757254273179899396724659318831176755428225525916333099867807556288577627587954910078856305423371037110637955665190254288739401705673162574601022926315670884596623181895968015713334627716956070632565500893874919811285385486756722378740530903046243382817231920039056)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [169727697506921728795279110168249886219935879345366831832581,11390232969025224190368140909508606102038407489762615823487784295942,37731153547163843334992610371536642614477591983470658895737859911084213029266993799238577639998786719793373355531,70581019603985004606720223256087,2482851034688917435915099392051006287388186,70581019604872646338391249362462,6155043909875246690897866794857220037814776156944098762275,1311151126367408699765298718906106302468339274313637413,3971621166606895749334604193318,2918428407213271075427886747050593991695911,169727697506921907201240698413235018505682132589852917603884,38944762043685252480997029288189486,2603980011265027247874289103612081844196470689734194,154937015138809254694170919531910883788521989447221,164259753417111612857012236798374419652290341398312613158455,10985694372761876091243558691152077667683736245898246921790,29858252277920587064887309241851457,36347989610424589072672802137448002,82950254386461399736955099655538590859119357599304,5476898216344900457463124598345,11577820488559841679173807396320144059606450259368002658690559745612,281815159004980933183323050761953779277,77833928138352648170875310955843258941031039376977,5546280894216463989604055260754,679528484469175005624969197049721457440411370620984920,546977864433459540506284932137590362,78929162243972122058729645125138743649533657095773,7880733741073656192465739358,985574720866067098689366765015788358442592,25962445012733952466680137309920866,985574720703768204152118810611526589095523,65442650848543003074790019931751,11094079710884059941033519604734065462569824234974630256784061865583,1048517509090578805071472,311810386104683416773501146569926058254933204599,25962128087993308903481781278219899,8615847119681118952646286972,291119349327285688964126331932235636349,271180767418438420582623331999615295103,362234994718233369408034506071582580353,34400759437766891080393138379136644,2463369306480567638752617739183175442492424250826386,2967429076082324603288062675563905038327443,5787361725185962923444386732569228795352118230907041455764,11169735358344089784498317927185855170213503072472467623963143544480,2221506862812869276928591581545175930642081,8589250751613829999698681519,1050912258466026196256283767073139299950264,40323728131241499334022461970915001,34400957528725801172453352184946376,8615833542823565050775150282,536331471165347834514038716812336849,281812644075321763204773898692937883346,64551335232726871148100455603925,37207964078810403788589497259983544288124653,123125231877737225966,212684349544309284904552044478621720317,1619390228035835811047954692785619718929309918994472709,167569943785380683807777684023012760687920379435114133823238,20721134053108227753959041679955852875081281247526362893,8451637450077722649916710678,69909260629505039908664060518168,58465819771589011213934436739999576838072644935451,281815159094112616011870430549858426654,69907498015659915682935819312929,69235817621356081910089396625189,70580937397474190655024633323307,2221485593785732865226311513789399848197933,38433020481921093389480999546812918937984817,2221485593217756065636497792787388205637426,8533844848983805534307721011,70580937397621764607614309736249,36348603640773332817431042313723706,271177359656683338692977124710313369403,4736714104946993145761260024629029117756,2221512845718262144488152022644055622819650,32453915510864815857366645963202371,1200343727941772671467634082155428746525711697241710408,7879800040531506121725288265,13364714111732348604591701054101844184423554263557134720842,7879800040531506121725288270,29856974723795912049418941108756308,896850608443695929128873394165444368976815542605338932625924595541,4736712157835671195200899325692905660246,766329988865945770550894162646859742255616699751210851,8507037007568299095548764006,13757311338027131986204800709333045023496250498891038498664,300739714525800978816940751025774007076557791082,20718713074575373658040483162416586802081787615861907323,364887933359519907732695522460077662076,271845137799605650004132390920220680061,36707051152872796061807221792361531576524675,4446990139331046305493632950148,20721134342616632616297048859440834884527705322764214161,578199712603116866558250497722916756,25962752021862662169265993644679063,11169735358344089784498362528676918792648252894028038971583826599836,11390232969025131387570148007348383763589827848610725425123791314852,4391782523769368449924198087377937342375,27720675867347480932954137489838901070498364489164326764942116462659477431,11419293828651481821852065663707273527567884216,175401428183101429339073570224939597342353245708217,82950254348338474662313369070804495467778135924666,10036429809734459971767902168787296773003288546,25802931515274201384863554146078855116204031708624353094578673704753888503705600106472,38389403069637263811857155986627808260847597513602667077261895961592950599824344441933484949422720614141780991753454851421034053214205,124841975537125593781133689387880790000420093939153658858773827455631476592529762400706559]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 14121532506187127555424869265292183727051589798819761283601257975044498045348273414614871876691512957390845651545146516600739340091103144488251406003540886755643050840775622059731927503982423206227898859293650743576952963824981836820224592254639955811091992787362011156348967169132376531108273744368165577214827590511263643491142490751467847448551264921797687408328221181459452112403655276561916052271300649196018557872592163125341015990044983634542703584901997868908145269186219405916633585837801914792330224486870742434741511178062241236049486253423972304474706963308575910708328591352087412849946100316747045676700465206973391776418501356722572989128654242868356088867460005620654127156377206110670839525772462523700727941853429782650735751670155531041208200509461956250539915386582722112115218426512040831335739584910478462717247714347287835829544577948063828084913234417932771486107017123138197725027046419013559956679155781479833845079073590698853445980738472549292252727129331149514016956988081248933543505946508357334384564959549525289033357767191623286965570516089950010299953041863308982459688067441370002299118094744878486991628379003002732285967090335022548533094670693191551052244690340648934648708955436593165485693583037879986244164142443601994099427323177611503908557146574954481611899283964928604205600193880947944075099459967155403437462263902902537303524719876886507078916819839688180163079111282219581465147030777803892863762580838871766719514973813202047951688796286585687270532680840564741935923671045684411261527129291870896462512191594286704608892095544588376417620395449095357712272047399583972721219207047547317612199144222757362706779323508848023668222234485124759750233208120319244228930759197470792039324210926915310314138328944365127026199314914587901639448713310355288354797596302388827123045943438986072160983746186904727108439558909874919557417888982636199622716423134399013852430460829635112914180381915129764605348303745233269407949620779766405007911926183426949959817184740573012547066381624510783752216396165988336464296821708069297364869232222745580207147166084795877042106375660809991637583111588991689304034787417448992104508886537891127687459029049610844902445828838383602038885659677453485700736572817747557808748651427723625912022235478427608531324400402704207348724491818333693624688506160724545181093687542154866175166171108463498465637356584406050244715300836727691650995798018702236086308397095980323726798390713397965464621073402328737755760057580453594858121156623887316036467675916316773566348517174966106911095708798835618125804351557147321480051394273197918982828347357633927732737207058914227353772786103733745896755742286954393784674886095162045790799686286931000160608527551759693704390149623328350534232836494282914785497180072835956242753837586734312011180484867720586596539667036750892811806577336027980944893087674575276855135309966951276302178227174828933854861831945908625884413631266515651950722651598122321943458118975317532628111540455080817728666373949478631081823984927396127559923759307359529384037423335049382621470652235502885949486547053193052802718650296065005181583749789144296743217698568604054636278561548159520460287343003965462732990023245670309220144144141284738392498804585619282432062724481052386318634232)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [70581019603987148333339675500555,4736724327786591513478630894235364532247,3971621164245460279932369248463,1040427758363174798394703549740631193070542987832077820284139439405230951197569484234646665728536733244623792742824,8207177065542196180011819434,578198365717096877491844785788264875,8615837084598515163938791852,37212286064288032692953225855205248040280495,11246723512589516810953726437758605279873442376642326053639669522869,37212167762996348385307975029131271460725179,67232975694721861198062869914045,1050648615683406520602425603875796785893190034538512368626025231751134533312297999212563100135958197300779657830847,1057562725047092685625332234752744594101784043962498462325387496371325356682235406470120229987202956362505674400194,37731153547163843067994230881422882317814307970457097853908924772690259460323290044600092571995934805304207843783,8451637450077652281172533707,559878120757253355600389289494290895,298875953875572919744783055061493464569290531291,120895461284069685625228268290990629934070567424944921164634300061223666774575218615279753703828391884337816045,128656660600580087620519286200692892141726143348290384487362300693709013787258651205788696487553057207638663674,763335006278817161016717870533236414200564204901868029,20317609429012212009515675881559235093584630431002763775]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 16944961749673038504722026063319205322618433545307649959620925803157045476584122602786195013967920860495009040641731702266812026325617164125762834607408510602789595032034998296074635706569314551261372153370242464646022046539813032383877151303012177965254690199388172601240670885250329979256293306543454077863428845863331270930450448211089026734351849909810900202763248708404644444932401483780746577996094804587964159260563042564378190083108913249822115327161573782689195918807670256397301832645912360954952796559432366024234951326737103933336204534248670203520239866110558902816999713385606242135217700197896970239225824568857320464270388466256304290250477953035286357984993299659871575555841301700551675591542163060053682833896462404768104095046350276928509078105454998704820993932215513418594256653706525754192377175289462097086598113282659071778639725834008046128112194838158942140565630462368262170618562678704144750313312980061348198777220613680875491018062771712691983860044536788576849184767755943228833726399709435188457972786867808881332860935325114921681321272915523443589899192948717754101161237932148838449597823465763719154810617442241118820085557766197337898160124480794907392433879063592723474419721852553343408397759298665763337957823213155530565147274668408648814852748893890076095014028591643215126137301336970548549586530698327800076081956050115842570682252038305025777487752851246389607885542123387625095867974791849215795489460038273200890283696374315416930595373826995785842302730589484903489111477793844265719113383416707373982462994017871822644132726419597304173623262446905831653045037536403887377201836824125203040232654210235101218897100969972785356456985550600238936828749500643527404203994473467706502534972470283219041576927525282763451825232894024188221643333673023830069388640962058444893053093533036269302633891006811926380361606749661680323355940189882403345270157334308253323814282855977214685079453595464700609823572434647719859120380411288395880130264463742147862132094497169059231484125939742167634850544325857672756352301347840958051499349458197450952471238477738299133354456033537718299123854119266745814603679247035442976497266209946642073628486730239264198463991732630354618630161913829147553701688637509897731249795339114563929674127439802014742767602780012092599873816466380645729966315749898425227559136075337659369178181114293741070904544226089746177994394725425265040313471186359001410398224950724594083043370938883928984465910589098848789225090929616657743149490987647416890347598377792010908589505174798322404682887578652152317926880895647247862896822498679246125162485484211537019014572639192829536277145845192784733826584876048991371449536002945723142076727133772089481377729577228116650480801853145010696616803229391339177906699187079650989336455234751857772128988287398845377917412128897934001933948434866080335646790025205)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [11169735358344089784498317927186521731401969822591493674860814639617,11246687603938542183511656550426797924300092446390790071186303853063,36711272118239452166819467100851403030110731,36348544258338844324355649970381325,3644650234838350151290476470798,32453915510862602392203985082884635,281815158975264327463801898426677043741,334986226591504511008185324701949403679,1484768754816504719983741172768680247706303097623519777,163707095806940261822754400739025303527345354154531,281815159173344406041517426980057293377,34401264523347696187571032771797570,1272180187259910099149986394638223682294223670227346108,11419337386788289903666587921644752634421617349,297767842154857184857697456816582468294,4209305655330424498022870950599,69917103882853906500916520690592,572763808951891156921604470799704995,173989520266925567022012827627902954883038932713064835290139260468944916068930814761249150187407359231695481037768555427073729448,4824324571458805870954524049629301819871552470291468373656297035001892171834770019385914772632445623222720919986646425571055215531,1037271317131926766536424161890498993077922607377721857134230943276278994140316722767530163037307130781161238930350,8690642723121028804251757237432349658304481186329348770667615167399580891524845871083736375647085395754608756550378415,8580824120582029775240297348928668390778295769861332762071099856146727015171548431292345436329175895129384479986131888,368942857983489192259806478193322846555629843659184573669952043231519200392296069236101101675860537430176438228039932200018355121,375035149791860123347747329672152864458688421217383389386879366528768124164329914599226045439272953495331838838062547470150378418,368943106131682348102526690450667808683834306572192178495199754995804592426873393466461955579674396336612361765662552211683648435,379096925812300566582428109582051171855598602502523538023411960491219465380263135738336861852028423111871362782366910995237020597,370973870067805991798506974276944481318187165758258450400842196094887567017551341920836936834145201691664161969003423968394322870,373681555315970850059814019378646711497324311339680146275032117560331533138455273193336911840106275498399895573457919644008555447,375712319252094493755794303204923384131677170525746418180674558659414507729133221647711893094577080853451695776798791400719229880,370973621919612835955786762019599519189982702845250845575594484330602174982974017690476082930331342785228238431380803956729029561,19787841759713334762035962303061971589562368502645498810,8083605564882602039736989545620494899166063585368665067638831304311846765560259836717157803690317514230176517665694651,366235172735324333998499433091620616376492698077762877795762121766075234271392137963601126669899463623440704623585436524404122556,373681307167777694217093807121301749369119848426672541449784405796046141103877948962976057936292416591963972035835299632343262141,379773598976148625305034658600131767272178425984871357166711729093295064875911794326101001699704832657119372645857914902475285438,1071090330323869965017975642990251175376753546186029931497152362211163237992471683088834486020191464968425100649407,8663553843824311621937474253177727789488655474528158736256708217704359805625932107319514208825315361260282360855897024,69610099752657686901765121537151861660053299021122866333009071038680162964309598294194050654986030516842402448010066895809,70980021319674951453303596641640477411046281624942012632968799476282827777714014474507232131290954986393374700306216100802,11419359170177415023324205472219245207333807044,570911811031785120832593610996786133,309093609858375166040352508296323728160938816398572600098315513200394559154315741065284050172727633601134986516341754,8523184196511127948449444854272686997853932816092284416136628197237571864424094592231346848402620681867417200728581116,4732377635471769141242207378598901038226391391442981938014848810625897859599343026145553120928211482297689277975419287944759976959]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 94080868529910464726311591513496800304703411579897574230459032262157245418197977393669223325034813134796892036004260463259658049772067131805746751341822937335761521111628269258777101542133687559012368230724440227626783413682377993390929902909661191240977469583094924780558166631434470398940106635109571636309138956024060067771386929996812541608065564904701386621724637531812129034179543471857080660834695416294006674042418158665658141230768786083030547047265898155163001706726774830992086912909072682837439398929451336892831875369073958743121764516212044740237761413354125531661866243619950725480265248603408610333166644769808022662539306773937961600786884286664522960477399620657840195183582243794843037604156011330378610468969994609262111604192147926487611975347876960128528141990626472527741354077013796065393948203470588696666027555427493673215462510317819102294807043005552128228583351920355471592793361378660043209481610756101498937323567921904654703580442102351328001405278274354688354642653217218981766927072614820267371567748810261872410089699373023291677776627062074742282106181692225343714195083706815172213282215501070141444054986853102631256220605547556401682464601742116486340223365492824764320580564942339008254626062125534406272683422136260863571469912733696615551672754396766483168855057448603591009204494084421355213652804017281440549198908312661426269799015357682961196210467837782764514242983751192443504880847662926839965367172819229733265854617656691906445456513581358567422563788320145723040915704829720843850595595391935865404714057697252040978504546359775097802417272517376764396682628336121929375941596540178461393816534681517967068489751854797034922480539195594515332714604955479331985785035039389878024870940661330674335698302986817679509641154697959314857485043264925833766199936278689105205884592189565787834595951410081546241968033174886340328345103925844946733946113858092156146008625454049598278400546154344660330448529653528103257461706955511125839456654714284432171380847508099119015502510609634379331113260674099643745168754413521268968343180651615307210991859631779231010903679247603092130782259255337478312343886944866077350890348645943786065990821261549918046492970745780024611618263052217936815195191808864466178076639805987039908388827465844600405648852425838803183338427646166752140843026984460217235891469493265744703137751482290466141496608847369193767525163582610789067439251569248549575568165363497858262046977429162630321314775061755487160333365371956608962407080909374526182866777286558029298248850127682643261469462534900526680945297208040219593188718553965128297350725336504559413227832075302137551866885154133558487981009911207506714488797180585118527283605356899676164010685517668843253418034075868809723537269494393114147035595051319084958598816316049475026639952325323437044735855755988121740125608889328480299302955273841165634936994539067866759851711992010859733616464526534741884391353155410973183400508826290865368177395539671417196071369293218553989806717568)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [4736712157835671195938823138435496551430,34401264547526950503678560564978704,25962752089563983969351706162406496,34401264525766285750619634541044922,3169280052007283877461758485694,34401353679209779051058353301923007,4605853704487773844603590133244219069150096677669758165983625477427272098299193579008614696646325264709690568,127005341597067236132159495156075389544352616556089222078271236729350429316474942143978283129313766713319335113,127812653109895741304246504111221724147513007432276457033826868000814626168858088796418929660008530954986562762,2532094851959735916727532074853246120512175022593466175580789847004985933640541365808425383833477817689512670368112944354,20185907669662948196797485226015639708694389285583955174,744729421650962622265929883117627630417877456458097159282017386163802842348,69610100987427435220935679432325180228015134534161723247047326261770037963264912749726138746373185738281309576329403933946,35992595757355279197165471778961212500452604,5568290322093331372357287468692287003254495843022938381137912448198777692591740597300796581786658175649654162717235324195,1414231471828736183710337326426893242136417860864357406002160327621870419985442036390657055250816616677002587252947437956096524920132,1038482426398829167846725,536106215588545913548920349832357191,164259753417111880487732690648792179742565768198268945278280,4481356459508333922265401890693359707465,20743132854905250697073035291300247707457367361094545882386107677407516899920259191136023666971706152404889180303245321545034,69691383182590831029883487757643,3169281252668782003083959248204,751348133529693199572493198198285393290756649229591885,9634907500484878180997271133403748229008074062,197679471195780738166527039363599193942356622681424,1393962083348150193603015755314243567002961,1377628529735974857917716623284116271834450,30600755633355940208287539752824830126945647043871465400009337494363394124745882215763,1017130215942058372774011383716812286953768458707269555872468392410120114560923662509195810326363140996660430218582,126764632968600560983,69017936546041208619382311560536,3347538578714851589891679167834,4536115777825319220749055141212,362234994638950804198923845641690588510,26773998929514030035090420015408480,2923826401698247851761364888823406310565218,536331461253361498745646073495266659,34401264523347696187571032772093284,8497326630018140512409386903919267814286725064743529953906185113996089212749485159546397812820631919009665780809835884,27585225975720745908779091045033326,39149222196315193482619665715556694414134266360792982089455258500924163609412245663742008730983448415075731581065524220328354831770992,40242806535669791162333527121765746,32453915541088109462127916481750387,8533844848983805534306936181,40323728127613983951363633636975990,1071090330323869965017975642990251175376753546186029931497152362211163237992459054368189229929512016756095370503543,71879657775652450860890427525813455512675658924882385177166356335287800280578133792458277891591138037789954170764375729530,8691662554417304413943921114322678564476999062456739398708387342340165434407770085732596958481185333540142393426290048,172635677713468772425578286916251640903462955421162538677643192982491758758090568529270885118510336349063973003662908837953906049,1071090330341788470469043724730828719177656099071591821953562200678014500343713499905852742406244046466283951203718,40891873363220322565889516012086663,64551337650578510377358805017993,1071090330323869965017975642990251175376753546186029931497152362211163237992459053881332149518249953135492998473109,1071090330323869965017975642990251175376753546186029931497152362211894078035901317065352095904570287175573377754522,65450342038150913602208131032476,71879655312726707025409664745074245187415211701546654494260373093826514850943838004695321061639135573698956469719785383331,90919815352679563981824658398711128883441218370509936871213316076479915,374371201945294809264201677102026636382392057506034095725924903910700512021539808088063389740566494260325161428724854995042805167,27475668578666269973764182022982915149072728516168269089791049992875275054089745377398102271410,2532110859325752011862745183572524733073278144261293941546793422619281216836839994595170341723505680135156797001366087094,35988370805602501830605316021668694835963321,69691375926674459633988532282813,64551337650578510377358805018047,35988370805602501830605316021668694835963331,70296009878328202699462778986234282787506337959367653026166304591062605549744935434376250238017281013764307777356203926988,71879659007115891579734930114997490396671523564217941545666929629704180978858772928655388790372396624675413176608738092494,8774372136760224270454461931407892136619595644060123654189593257071307534578212249283793523736978476074264509745833424,70971833087706938807600796828243354107592640305666968184001384374736285982732505852901874231290150977864795293759714731473,1020286657173306404632270398720504236802372584849059076560774725750785760755512669500264082578281645132920981136854,4671454717468771147471214629913677645613903787423215901424642476767600486985834521485605866955838284823651662683526633779661743577,8665784696443007611334029852596869733493335881106212591820839131091354404079983787611540202963497817370822259331147233,310488127422570156375375177488887095867233878227229115314513569321630922122698965392711255923496452555880563346623723304988803995837507048,1060869473037234961456513334647503620398496238565594332356886617114206250373161267058159850982939675523590219998697,11419359154224650595211998170717375572495050221,18198584218169183142734735160084068480653731310,2464390502335373828571912067832142566528269647193587,297767842768886324380384621056123446772,69691375927707477293315879183865,1041729053478947349439997,1071212344503995058148306287771377866692001584778961902465099432962669710256142077236524642519363545045154371053054,3010983890550831306187721106739823090181631]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1086308380681447656951273522025480493632975311179536810053293361496062731758932924765750955854268586676157663812644367609034088082001629970836115067992750569920507235487942611006927292461984856318513191873620121187811294875269419762258591137532874449812340355936989771027844472162326478099325310206105783230740881098158531519302509244183119908844342228010093490019172942193791061602605536797904767044726876622973404110742254487112134029447863813847732328529112756443118892463120695988743005049068751044636698188553476747341595983471115073789330484142637574805831827287649455603354273598786259729707744939396545789531252176113498331863527731065127951853816950830916408245827967381182162007952469353559254216720190808123989659131870739235838018391376511394180523581263046073032340304780986273147718480004278956297936893634112325721857751844399276063691456290698697165347837024816937710227220726124870862793393371419572580562802487436609785147544985123404009915276654871546373523433806380911471470580681460225095198819254310212968892389783600456994734598830519384546240955148268468018496689717992471771469031516334639273966336127446314192448803905102082441491175974495911066908544134461113757425919551711235568788339307874997863382927746186936716775992370355348447879424477281790716400795625281330944797446450320438370588443586753917357529323033147122847779755663056259972454868565548704208203155282952987391131787954279618495066794784100869341543288168700498442135686009478881257075622890705609851998438729524380452260046806855230616566791009584018669217985291940418821921576072313057601201623798229599156960721264573085972849702029452465039040077450159739346711218240872057733944531627353332590925366709815374322213044682704328576457920252820326756011006016468244800825799482368160971732878224109789052152486544562725936032555022600817551380649487943350463671662415205470828137263668210247490803209365397406386323874727066395829444863017407718325759413713720854039155041709535923425782102875779847054871270358608545192013289356551649767920611599797651855990658053604350581381741804191686080418645304865232549265921758684891629265452605556157838151977649421408479975378807526039796121323305241590032066135180950673492581372395417990319393369298811882319757465394862075298499082020589341916436016871655880170778303676128503708196474734921412679833816348201607958397864698441455671918162236110254648285124711262052456124692237705985400394865315558731220313207888433048905373571392617704468305574979910713264334023985150617132079428149290427411114225586860884661601702411954195717643570538109971984848565141795863765040989147591929963179170778561595377747215627975561242563428744045646320702552364240951596620562745942197533151668225842237935157176479906333117372654635495308822744875046321930050052441330684303383808874028679562431894116762319041234051967132201876184998764008158702504037673694653166769504920556068976418230504909192246276938557167681529869383534161939010888367829363359636987979665173435007517176899598489781329509943285524735420577614702585434632914832622998309329388457749)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [39516462838838555129425053169155875197430527941065463265680870340754661031120991219698252754549168697076939138776176686645482990183936,71879662700903482286530551733900535511378109004770006856691383078260887175926411130815604210695002409780344793206253266437,5659067615511247892751439026839956348950943349662475730543473314309876725564617748912363233424200461212583863762534114825,1071210271181246203123659791589288513605407104684211694338963574182358904477862093246258147222591533491533725672973,4762839094584240812177581866155406850989200150540058402488906420170298026477037251415085696149655556505283534236868397737225332238,4762839094513631184859072227281059822000311291634066268798566345308941907998655313268528094819109499475640145608692025051089839631,71879655310321542530880021547361087188690975028403390671735418744557702729649754392310520341764651200513769355378753119762,8775327486306215341430235725882976490292939634041409573937534279697174953361646258587600091161536054581849064877434392,5659067615511247892751439026839956348950943347853224336210407760816580084803869188705019723023566648096059113638891464217,6039699500857969000269993772631195531656889401581654195770849745446429,362234426345247027546482342635132528159,11419370053895838861995490939502923023604164132,93546855033423901963948141558262691513805565306411,90195381303095714107065505057322398806740537343148157798819372,536169201977744753697307217272874541,1071090330323869965017975642990251175376753546186029931497152362211163237992461713878866099151144686415472998065713,2221512845718262144489037520402789209744946,71879662700903629101798949002563294257728672871613620277924359025451176876258426486411385215046415880648308509167417665077,71879655311524106425679022801187098635589397298614540963974051401288111946685899415961373750865265879501224511278061561401,1631361387635002802742304345586505555779840617553241658,297767842154853557047112851809169811003,20742921027254156850019008889428652848440312606373681823875364408474080718347608987989252179703877920010073449970623452390974,68470278517258043938799011835584731728978263275085739191026118446784916249749780892596131224265709309165735767749874001471,8359164087264713820669627329937565829348701413563030063633358113621540696509214650719021143826446081644283862060213824,309095563882538087385789280822042753972642032300911192489100848251327481803903557733589688150958256532073531698161217,45036969968687645539515957891807380330949318524861853876899965866550431507662480546473988628426921198603434071477995039729218,8332330728997342189765135127774797689585757702514017891980539744979807673576982136102975731124679552527889979993597507,45698025937477894138467873199840151370777723207826135096184614661824837298898791892299177838866636483451025283503018398033476,8579824580436797486476334427850283804203860682261949423127163106341526560563271295237922797398116765857961641687230021,45780657933576675213336862613344247750756273793196670248595195761234138022803330810527326490171600894056974185006146317821510,375712071255216127430217203382295563474065118060716744217401603430114101381919796068895275340439322619627955317045158677170988615,371650543382968840038256635729742218205359399688584200406116721231948152200563899160145312831497711909524354910363415163749639752,374358228631133698299563680831444448384496545270005896280306642697392118321467830432645287837458785716260088514817910839363872329,368942858134803981776949590628039988026222254107162504531926799766504186079659967887645337825536638102788621305908919488135407178,8415808078533438025145116488323718942615177587812719266397855191789076195028804467011498311809504666882671246848403019,8332330728997342189764500986252651461310626725415422969018627234604967554510262028549922049248500632641779763855337036,44706441984292521240040000237790994811035116183379713267257641468913228612044324873561394023207063556179638465465483360577101,5578372306821031999324691552714862227878140041827311101434449655924684846615842901372843305733562340863687139514743105102,5497676998130816105897944078589768106805336737610649260991557104526086249188565174248010398844191846747839915514237396559,8774371986013142753427456736531612422101009538670486431513305987252588958074979746165426754135400572255299276439135824,68934276542226785326001169373760435666203617733975173901000654071091342893146299091311559196325867298617452368165137917522,4626633635499628728261220119727955696988610598850669270224298118307905171719036349860725144806309251041021986294813685010097350227,37901262250019415205723287057304387320487726422806430850072091532566542044703787213422320917260692722028693660453826601314788692829780,1020404965059668057807038280415064119943314492631954631079663354722920515357495108396068064636322402498058081379925,560908521613377895946628066488657055498526709549682721794620772949537306291596692984126233886141755329708745406135119263147606,18217787571679392034519435986913812223525411122566952954541026054912572507103522338113743157893278832983360755303530254451146558827243095,588838136321855079511166371747620096733804425523515225032702850641893933194163450611375723073379793935685856084705188656555616,2967432401262328458466435182585465026750050,8774371986013142753427623610518793743201196649741280927772259323543394783104723087448639493929117906441044889488696941,766340221161711717358096370419758318879337599387281015,40242836246231324685605837454222968,297767842768954025997260549959668115065,32453598597003619515238981732378235,6277847120231589531536093188682777644643781145669902542496,10750184322522089881097888078846371438766892824,71879661469590935464471473618843291128240741462871768075879150652067007993579621127123553608350595415494694733960292968351,4823767714376567312289760035777392628306967758284636921389375107687329371904719068776599464571973503866773163018460057501582862253,588840849704075569885831766804210625925654720263880740773908352527735746099792477607451793737335508295934987998047986878883796,588840849704074517738754684126924531438347358640892476468126441600433669233437231177808542392752836558783711621669028572014550,4823782918714287753183878219197833217008918162910941812835406562797784327405670753620951722448828131733622221116456601680609388508,8774372888293900033012936413382371490943173265051318569779369578324394677735257510909935054131452309615345969915865057,588840849704072413407857499988412752576129802722975114225557438699825383743830804154760575046943620912757157454603022275553264,323754814011018009220555311596110653214898937697862319059718633630728220685544483857045663926110574504410735044484572404302946861821569023]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 100186033656487972353461698594543966244724653703991781353879068326931125148144203581702705346563850071783109220031952848439382463866825271837491840916812891401547219854961647352798351582581284049169080121521178019708688383359275753508870902512981805423297070980226556760030993996294478614334926905952785578262760202126199291940239085883770121231064613685172612779533213795439615532020995477801926269010802770116436687017350688050921400741494550725626393072834668479712746810361010396629986940142815031912922280377467770495234009065377738679940926984135079059330926703880880997024811820493850697510996545994961059968087996595941695002859104357902459814321606310926327681694109674539980437135414128602630948649149949680249944344992863542476363938380173180667855748956266765398502285627261180093425640982949724194038917944868056209790242481417950807819199842000574688081142269663623498779905834767371854473598873302546874474240737862529229510783341047136024697829730744714991714232547242952802089205969428463135095261507045649298262475173252785931255210594998641307075779937227461837008454899905123201009147578109278485085109122968611174272797998768077150849431079352753343515812916407541596668262259700622216878301527904371891046950319876569911830803231894220787412723706380136723848051913049732951861943528590093979579298204607726869043547460919825208999613307443838789729480156329060693903054643766403607342771902218496655366559041229034216603801512560794782945832708079098184182945553198334178418337991748366492304010177811720237818959707975958023598021501347529242867535770982076813852648745818257761948005273565970469495936443390333711538923958842871989649601241588283195019449510739129604470407198882827018044365110011306683097187943962229892588260245282809032852618563801742858106215328551171280691040243808478885452214134833767240414936627722064756716937724865341344359761738552896065671574667146692637901944422120011281089668833167220458572917702420485527738123688360776747955073949926116775448144404755737060558106822578261964065476912798135702234271751323015175562091074785763192808989425981206727671181158265388518238270792623725756148045849460138647641106467821451984704064186385859267505173169607912547330055963857673943680638055098366794793167822248755851147005045942657800302374709840687698016691938297358946286361012006525678240964095576834703923074534607632042785112265243130827040714796459367484849314765217085287233062495343673698740773663234705887339974274735606027124705919522619904846279093465050174818740214396032353571962355658026416756347786060288840207991822204106836392982824228884268293359673517698175597018469463236288201438223467052737815122552562680576697440483702586135135952474331585634218521041555986850021764558208621326053911739574312600113407009480086334973699061746138576269561385708688146082370028184453077681345116822360967214268297356421332928416960681551695565502955168900198471471763833045240560987417730392052401845708872957721244641292663559997354564329959226061949381678732)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [93546855033423904722524207500232644850424106690720,24621416663920423534979999540724736159853160836,8774371986013142753427256467376137628686365050355957198824672151233849245634224577371890178766111796288580325250017698,40891863462119040783928672781085092,90195601982453598795061108659294308451262978441581752237533615,8774371986013142753427256467376137628686365050355957198824672151257795219389625724458251268703459214599055078896806360,588840123446296305795713843400057935756052617058208745832586912902323202182751418026763479441358448076462960516422828929690075,421298184194587921014621391583066763500021925968290367396199770591,93547390251306673019228558992790904973267954969059,300426055094281035035912200494736583140,1071210271181246203123659791589288513605407104684211694338963574182358904477862093246258147222591533491533725673964,8774371986013142753427256467376137628745655123394912654658721660676118544936254749740832528405373349291015652386122233,1071090330326110257273799095256926623213676989124740303472919653933714576636966956807591615788577904013382701394428,39520851319869802472236769722556968574781082839191279338633862680146530068578965982781042827889746193541198519244245647626543455906303]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 687554772028814828527920082256938766688994198308239125498722499167720650800779772318605324307858962002389853867630966412494789464535144362102323190101149665575027264515054980768235121889950316190977624810674480075863671958774676094291962623856433205659330440137113273697352607266548239475337484996459901912254608246388886941208191275740947637126736991512128124081775120533571298222963718718743599411001594065139829551574782817639796948418953962360613288390810866625380099447428707735702961380508464410621954690799699303886718510246199840087980588424865584168601358430548741658632782777273181572121911475962665463395774535401355904064787653887424290287937982729869113846505998226719734906350476767331163872747310659976033661238295606357015990145171193311870545850598625019452785423833396065852128392433176444833893708685199715114376920533831321410829097329955466982612969984695913132369330110283215505398003948080997030229044364357299216918106326853270752434480890661531228516063537695137894598747476215907669134679697625219945834261649592762199321590249309929305772968245249378612439733332822152445428405586633075751607561450472057323159868062546629955161615543344505387610677562930167264133708329597913978045151785039653223025954471471281549691756443756702351015992208300375519277242251283484421935004490833887487207718966933924543493125112867934050621442902127007286287652465456465738704808426820489571353055044488348858679625866231794066448456171853527614297049442588095251726684013696418881263914181666716122999747519149431505161683061322895517721661303351257225019237569296503555177202708481763442815305435233706952406319020420275442999024716721496809036125165588286021689106426312557496776288417017449867206683027385193026689945598023067168208840352835981847164823522148547507233490501129042625863072383318526558671220705556316618190994597291101439600548249123549071919017215627057730848310193475937083023679153490899600406504583615008302394442359734735341008890180838782162613786046061278371599866583309485284999519529364290525172101184351957809160869682598494070364930613261800141076803606776362434514982557881348660443739779660165793696700859366466562570785909311058070115300493108737594680255479510314208484486122002576734869093199804569183975303522682823732303331644073705079709207075275361957948501014119955899323094260791686704974997744377935180326774407929640993663677101277455412693234443499239525237256815851220170700595937673942264995502232762878560955672212953327467106744113863009329970398724357709323095547576959389414648497012772250896911804440866520916667269033542324907815747930862645508652611451079603903385073258180400076545390089547161530476789167636538856338113140730344928806058457574370418795786900324384324590115168073063940429452791308014921915297823561182878525257971992957247757971463935847014336248)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1071090330323869965017975642990251175376753546186029931497152362211163237992459053881351978319986228328166181677759,69610099755814238225431952704098240545972944874652080700941289475005691350072151105602591537637308625763764314988739668681,8497326629963096545625625187640608112799474978164412394166146367026387080604199010520274177426951473735022764332526291,69610103450203569577107657405229218241498930582239131817593107929619627401532065694129047753435122221038242859970319198940,69610107143991307067814702388660115098633882405321591995558773885548887625968990203619190217383977760305609226586664577758,921533980321584991876333529539630985270721203238913887123337751266,1037271317134167058792190574663160170019467160420460497334734663943650766675316595221714350211837234689722837740259,1037271317167763229924857637821521804227993824592285179793254406967150603189773473289416764392550397088796944476900,45615393941379113063610083877112029952285137747396550469944383826641147489503284564589755904780400509525382779384163712740071,40242836246231324685605844165339880,297767842768886324380384625457659652841,8497326630330056324184036629498339456047808888691862792433071346824406775626465975928109708148666243365716754826373871,40973002933926670769069576936237808,570248499278146184449110601362274698981892663358375171334653656470655026844171601990261381070969457133037491156906829733276416,2967419103708201272163370914368746516753153,5457329343785708159184570341527221046268935084597692643603578052080138630094552030581922190199189693131653928452163218179,8533845291507377377189440261,70971833088759251016583825399486677394058725044191011318591531793054061444375371354600297184868069170476995601767453534983,6277679481607007871180389060731415769289283604571862346511,1393950781015517679604295926526328203160336,536106255201414701339215709775964947,212686864563100137416446630164515629845,271178820010007230717133407032022149910,8774372437392076608854361586303404589437441841335197942586295120813498654244421999497564147887695529919622536491019031,129500668091264433936792068290164060135939279264304311940897733386603401405659213615158463315097583460290767641,35981735964061541423025716668727305496013595,309096766574868808882954277163877591327635465635490787499164965165671207004615678468653286373312835503052863981071137,82949496014106050051054193640791834851499187481378,173312681677688531381818982326975060050318447349138322625376230669819852522679153964452981868555762320549791638428023889204456268,11419370043260716583817042263760384773973846863,3010972591382195245054274934522014490274642,309096766336340467588201691080633516720792164818861274158747608623020602360086591280716351079026530428959160751205262,38803245693227757678422257218138090881067919,38803245693227757678422256947869334532696976,8244907528134404191730374028856794430109019523419701705169811101333608327450121639248292022017916753558901808724814846,3169373140328411876435602877439]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1180315079149544644295931720481668493705111584218662436604997061780513768420171483037241750038412839841053114247127409981168640538076375749547621165677285788512117658344466778662053718083115481950848282657972910443428650733880489282783599074017563767019990218986922681620329764527294577073741996412106031312872398407988660021882014746897657025101867043319887640757146651346523696049259489755410015613972243087919401684471968997442737201239931274166526431126001465257857074247169869682738958873958268769526812356167777288147025129078940537759757151284071556618701889102891732404910856977927403088169003748364180278413719371245483163240757151115906092069653505232446133519224094349240772433043562725384817782023946568518508240494529406274205603382770829649495110580885597532298607069077237608239957513959221376839467720610727887730345759629414041583045509250853324023141837823715444063498818585658062508983403854107370688761646083071046397237377788506700510123813097332743403938986318875530877543124800151337126355624017498040842707912834018473256848980398522027885685904330618108253638367530401568886937348483116067039041118525620781886400210820173579869223227881661317874474165034543794308670984860788020942359283446130762059871931925357197899282446910229764534378273091383263699077815216744697150138248160119536150400668412691371716292293979009664769593868343281277430040715750643956021685476509772318620005122805695933350109935840846098364815236298260921263431353200406803351523818636868355478978593675919649273714881352934221464690955777905001040916067278142357099047623467691037118260921883336262199150435432944389015036422827057962771707825992220151396794981727878087856066790059557703216972893957345215392601440573215463197184230752418398874404068833822611964524644093713186717889216821159429915641712622138983762340966133296126012083007079766817669561569980849290560587010656449276867909339579452319632299760001664114619145870794585267453529218183452634089541014574856555478529757447320780235105056557537117718904170239343867772691058828758009494392255766591149985430261047192524157122334118492194831252048799522557088632356409279138590779285117173327203704003093062415667572753363168041535573511497240393059172108087085416559227465983570428598796042483602671001841700413669542936292554221861757556200725083560120161232236223108260304614800547225200645327901029560290753980850789741304478756699158153793442987617997970314824279534857755844097920025950667980681339660031156807304158709930152354201898818390396464648142390049421899671539025177738868811959023289758938612663663155670008464748179048985138340805308953009700582487114971731098018454737913445424308085889482360201535457287789250349090816483538467323763899094182808820637536258828950565197975009827063672774057145093315222889541050045258566094192171533292961306882194393345489582579052924211824543582417996138436255549187060574048)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [297767599320549960002950986585595096278,69691372300930018442830211558703,8747283107138433801686931790133625506123783484688877969732868333107590573114401405744268959703092426962083801139883312,2532120709827301110482548253332549768794567150271258631047093354350421166690065250930769364738028777278329304318946159921,8589247504806682855256206642,8747283257500203065996020091339043402128603323311678659605378805346909134800546849459002776074536253698443903458454835,2542211320508136983410133636631545447310002695376602742443540544933639380509295563416910573054983265575857140767540751668,69691375925493147428529279970614,38313243082525698025324901408893797280099639,38313243082525767351176026633343068502338872,38313243082525767351176027209803820805762361,2562386379444690082239589985800428718261616050636145668338628270325597287868627183980176438155512614493184543024425839930,316485093675216655239156924055815669631211153976866788606883185838578337093325186603806848140673887727052549833993531,68034393827318213474922277212643210247267090222879403965793024071612395898163104110858663332626045702102957311572704341308,21238955110708687380616800247546747422245963465950297276628327693963002449819925035745306726460274067879424795751488877079869,37731447119471921382027437310405583997889013686209881615952415531305546178967269581133954159026388374000041569600,312791306084509859617538069902051071978721635727668982247697248497559585889578760531005927001615807759733977428110657,21238955109477374686979472772163027419116475534541555424426282485589691852699848335568636784460527745156845156779599771839810,4605853704487773787564096118973326404689458886391266411542726485503837026765944642716218548070312413226970567,570911791224741243513593725497486793,4763516263893156698679374551444890574823876660509805219982876508861673191877585126999956388447052220824534556244339932736308489678,1393956766030548562751304224909013226368463,2562386379444304769986871868637602381649687639881064302573135859765624790828479552514611879886445936588075672489506745808,309094812348911599758956087032776987970148783767966309138108459516140830857528712819978126160942460648566935970229714,3061200654908253796481262115524548099643478943254678820519360930257018252172723992314706661142555668278202636060806843613948797890014,5578374773054000915233326828831863558397116836506046417369886975542052576877645464762794854839999969265479170531935759844,309096014802713979961568766446842544110710418841183747442286704605622179494484927165628284777458279758894327266389495,2532120712232245458261737418281265502739520207137588566310258303165912354597620055501190066522901193171242404559359946235,265859879558094800544812337309084134908,5578372306821031999324691552714862227756686178975150345331363801002840910080541450484795982526778646339175470624818703871]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 44209993144334464195618663019494742872712079746905142222013940458419519141780777398630659833766382423806990864352669046573749467287728988818862820013274169792208597800672257316425170350757280500807745038278952683587448094562909093211622095692902590345114648203485842498693089712582852831592500438135074253121529482253391720903159567957401474865151132962014301805789681576623729592957127854865374311668919620507777623731456566388788256844107553794342477145665194421245127032305913050277190395853890950922311428111814415509020789150004194485049693755543411556211827263706440906850927976943035662465453987419426152576067098921063986777833647172934234142486644657149663468718220339470800446537781909054482997862124362660437278397936119039031461668881547311574525425178805502241258873897151344956342737779662469843974808046801236402106860640713179742068176481564682189709339878994361294731147754530186926829491179579924206630513567284962849473528163167130160736552859286770768161999579043315833635665169745932532065845075521454601346311239545224423765544628112813413598760974205987783254083898722603329956325079957812587755927447200104365801741069294640147514510034564582525348522585444187567080902850613398825379888249420265304409897208933178012711192858628040738878758856748952005899785056798106256787894930987543549857605722087686846814489795558453403933204492657351683316915783915189260775069115086031914088311463421749953071616404549828593830433826240756172915700250262690482695496300111826311445566694709476962278114936290088277148858280428242468547412886201055657158110873882936363915808626887049113700277662403605360971294034913970548989495801416193425034607133993719650714866555755849788020929406749966183118859051524428311069256298046565864322472268935639470322757608149335041203239367614566513997231576965677413396625026381348085953123804466895665526207814036618056002445890054139407606736988286009173530801034339765588886128082257186884615227358645499701566362407937761162948968208764252442695427684430163829453698911596860297859950522518351314051994389534740710358766207032723643014912371428810556200883416283196594494696188737377112178581248973728351594510200679697498587868347262031766404454919039332600427719768425870798846289368277736451959842799306447242157129886118917079523449531921559052615957359266963417478770718584772894020926291123021955132853475155632056350489859543212060812894277747150080086216756235424902751345963492010036967503329512544188841423715013742287125990926893877125190981225081303167421127456673753630191719573200158220699821743628447753553381328154662695297303987775727857877898365905987555496182784325623001020945166800943677172709392199044197846561805840458523011491413781737936736337498744689858748444240701728950215094045970442765246486618688704684284710018344278891708008469451200026802774688039179883512967379047989692299016996546378118302554933493)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [374371201945294809264201677102026636382392057506019269814932195017701112169027254588525691454059522127469475265263660141870427649,40972765238558352787588774011088386,36348613544293647100473241506721448,4605889540951162278079521156055369140367311240992417189447316349036321555049715465609969939912632900415237805,37731300335560498017450694217868284664324802706050574845960496325619825415903199918106237677838989325956102074032,1037271317134167058792190574663160170019467160420460497334734663943650766675316595221714350211837234689722837741233,993231446619751845846983582245491074245194918324621311143464251922927444391859554763623608786721794439932165598898,271180036964455537027206124799605354165,68026454319461856524948893091272075173458048908113767506412248335670765496639543689765476147099121269969967840468955934410,40891843652658051479112226904387276,8139014636096281776129256945761321856079454254619701871304005920090386982068832052275151128231006100287306948757532367,671103149185890637926995126780977552085436730486655746698281934573537758158354467260457074369340560785805095697755858,4722653366777495269352516043917138964192,1037271317149845271987435204137062265983446270367312015815377210687950690382063138319975476829503377142624087551715,8581055893497394592510129589711144635383603334641601866602461470308428934390897548477365023940296689102430839305776882,20742921027254156629831942757197755550101243966154079805184827906971058459232764145347279202414547772166383599886422683791106,8163058317383074008140490025877597647669047046,8581055893350610681086765012968052098084269770430621707295691478389220325666859822601865588854150069137343483501195016,70296009876374178527576165801040347328144937611757454140293537057471954078006300385331250390393710256616545331898140962571,8663553843824311621937474253177727789488655474528158736256708217704357247908842001427682434289813550003117468659330828,45863289956765688840949454778944890732867886451023856932514893883122872204527346385000546731601452322571738289554960991498000,4605853704487773812011014511892441688854965663119707589160131178772292088120946389338513900432937965775335276,5527938973809995756627548635672286044524313553396102436764167646708254587274085966098514659473233561113229874963652128624,5497677000235330494176375321417495596403275015475991947202187406629153351551394682781605820341587372759627676053099622260,36654863282286227709677747097646633523443164565858865857975504682244847720528300462182016041429246061942953287956989858980998395572090,4671998683989855637145370152091191686070375473347671301764903864467647912937931371255912166626392205876704718045248997102937288590,2490028667155389464110067705360531839227423421552556965220587160760767351425475143890851525970974566158636721661403249248453194264464,4446893415671782936603387015059,1037271317134167058792190574663160170019467160420460497334734663943650766675316595221714350211837234689722837741460,8139014636096281776129256945761321856079454254619701871304005920090386982068935506754677066125852140042712098116054933,169926009055266051111583275066964013466429390570734221764626492577627415739628656088951169745721513889985608283088501886846873494,169926009055266051111583275066964013466429390570734221764074285456852060009897867005045287282330065844915046942447871488386248599,20742921027254156629831942757197755550101243966154079805184827906971058384401322552302580417623207351204824631708347520888728,20742921027254156629831942757197755550101243966154079805252257393122799437193864164789918121665051667692514031786939639771033,8302516789248033070636953303162732436695690694352311997954483079588317280639317473057206541847880917197996296266428314,8664785156664732860836222549923949814719397780591340940771851593792451093155329121026620339731927134839144923785179035,169926009055266051111583275066964013466429390570734221764074150657118724256698892939085190930591398564001433873282067797328899996,1067908091873943698161242531664232568828048210412807203177006193771409612920869892819598934509823574528032378040221,8248601465830003921438441421208139754289289656709418631278917610848872706221002958100546860374198021456132469365518238,557337734059560475754615671696879992382682017398930324936077677319865933003610279980295433694993048513804326780079176285269919,5497676998130816105897944078589768106683882872949237110555406097845456736640084048643142650527424969657551942198879170464,45036969968687645539515957891807380329954550642649020220113917518350988404126253788810037530845888378272103277283766475796385,1027200766536992569655254439451229660765398365064887075310248594274285541203131643166451365545230875949622135730082,169926009055266051111583275066964013466429390570734221764626546513977402601204422142515097263366732751993376926825235243354664867,5588459220407308986003034986980498992890786592228389499678358965848838879601613621891841119978679815293970413088546074532,45780657933576675213336862613344247749761505910983836591809147413034694919267104052863375392590568073725643390811917753888677,5578372307873270870118460581087843783029433855232026236184533791231953859718007457253792957450280716914894117637279821735,5497676999183054976691713106962749661956630549206113001408575686340058621529981169921616540160276409682522143513131462569,5497680695827042265235549921732216579176805464985175395534638552184049593096453653543074379646640486684804475772278517675,5648984399621197065410701435716768056188311663783762710739559998856353164699002942290905162065398562745501927255056691117,5598549831689812132018984264388584230517809597517566939004586183298918640831486512708294901259145870725269443427463966639,45615393941379113063598883786336054989804404740242766286987985214216093471458026216407078089980639252513745587805661914312624,46359081906268142737419788507872922409611360008577582658683215108899799986598876480460415951725318947967285701333813192404913,8304979715248758320638373913022507801593647682144082348636173298459326994372791263390300696842283017675940698603499442,37731153547163843501866597552857742801588662777966917849074150720197710681382279407883437304434008852221759958963,1027200766536992569655177029597452045009156790712031249753374508535169315731119911287416492269330128893212197236660,993532060070346896500153435761880109384699005690881576086914785167283567147086853851889290297532863319498480005045,20742921027254156629831942757197755550101243966154079805252263978756688373440555474373037159602936410663418024365250490511286,680953650734989257730064886806013455536706665304272108365269007924599188601228769913310640933061789696006752695332791,1057713031772390210951917161510939111668821658387448141513603632837315775385406244674220000434712374223625468882872,8664786058560159969745847910670162605509550692651111573070160510097557064145473183561969684822490590969406362960900025,671103149185890637926995126780977552085438539738050079763835427870178518906914674603967475003153677310555219340406714,70981927391724977256069409448835606506980471558795933099968155931330471856770339447309211231371420973007605629119042269115,8248601465830003921438775169182502396489663878851007623796824283430490933216307183352580378590497313359031447243042748,8664786058560177887703785333103847065047795240205336546234138387293836264058280893896939126110053637989352535817826237,20742921027254156629831942757197755550101243966154079805184831198382005698410521924508990163668893417781179636957757587959742,20742921027254156629831942757197755550101243966154079805252257394729786533292649322344631942475973672379208719977748875030463,70981927391724830472157986084258863414443172225231722119808849161338552651084618684245141568343704491820206581075102773184,564774613708450772492824721646312072559516475547906272550056682958164786771534328153042074312889600375965677382956497206620097,2592645885283043942538316053051616514659010880959211853473989711842847726173319060192957857650429567363912405070725099458,2532094851959735916727532074853241644299468257587167944977082603484811246463436492226488287960314301834787193593803157443,172635677713468772425578286917345366471730695906293628662152163581647521909018500311871311872129369044075185236798876140318076868,169926009055266051111583275066964013466429390570734221764074110213907312681600694268267154641461629992482527308262799189179740101,4626633635499628728261220119726588498407558967688470419526179457680585894970043016968128957471199589353317372655699560872122888135,2532094851959735916727532074853241644299468257587167944975436697143939118366004123299231518243410146510613854766644703176,66674807898900740310050872899676748645002889253844597729722416497380450157107872139565613013609534385016221852829875285961,690804152284087877533134646831049358987976600121888470032256081275660619044103072566164207496783018606208409692909514,690804152284087877533134646831049358987978409373282803097809574572301379792663279909674608130596135130958533335560139,570245937188548575606727906798178375131620675052872521163221944422654713674420372770749701372182534611667429822240982464311244,2532094851959735916727532074853241644299468257587167944977082201308935478173079121673804260527478676709120609814598234061,4565178071326978282720307873412717279813372614062102769890427090254042305185971243539688480290745725771831697906898242765764800463,5568285393234755012646348118449225462622608000517915806515441529828518506398463911087587128735964516659843562936421429200,20742921027254156629831942757197755550101243966154079805252257396336724577551639285610820394799623087357337736063478921277393,20742921027254156629831942757197755550101243966154079805252257393122799437193864164757249020192969978267282981552548420366290,373681720569855199765779066836492687924387766750018264881871927476401955094375288514394965551789097656442048768819835528525492180,8580824239715575638649897860990258472970189820259440067646706711803066939373836969983970205442189700955046877084102613,373681307389700878387200554922184448743533064725250193505389193290947884669309626608725870872653915884553942602223899638549819350,93547211807232133047320302300735418695891179843549,37901415090125977412332709030185946614667749891641608794146572281859136357542534254466242810642214750515483979381951333327455926726622,553554273960586380283301447428818763165824130686359127563305076411288163324494450700464824095428679858021621896402307280646112,575864912907257270497903950242122525312163328915517064317284660511122807315826826894881068274063434906524584076995294774013922,4764065518771225294229391101594788465097805110500327680026663389296414939423520266369829537705946253419626105365865060469013852133,69610099753409220528252748837592815033518382046424580943661597044473149155611515061093058605483280059603307583137080520678,11403619072598411363012123291544874510991900839814145939674633286177776154995584206270755546706662444824632921837904815813585863809544181,38268557045421410103023515687958808445452753768461073856680461681377279866392839918588272867435208420651366623749250807667892940812279,69610099754611784423051750091418826480416804316635731235900229701203558372647660084743912014583894738590762739036388962296,38268760813940863906265181326204696637688694116715049731595131731309520540383208412142822752587485001198805357739536778368168866459647]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 162552973794405014561110799213541582433802361134916951507102058238498200787956517498211271290702149431274755158061234671566860411183310081197618051801465768240050313816595785480330444006922215063087597974013713026190960277282782271875356747404643254334915677103650910211154385854381967402141918611473041221833505024610056055380894968746400217985404120873890123080673696418921782987822935157756449578072971699689897243367177376533166764425269105451216503269845348375337443551330196522524349460532240620687535311244807021508413319088517942363114472003113930002047484848622658932397200174946634947791797586400539632769693061405680255914618954767931411519014393248843244501900637954939486500583770896416001843152848253095763656933314046630660385002825881330610259662088939877250103500073041771407636073508307245786922704682462879030100773507291385176367983292638237843444382589373818092368388338220197794848388524170578972304533137427980856681619526055685876593039153992351335207560149118838815148226590568713738290785986474202346369784043179132149800238019077260991333847980932875991519455946057185998339044010602428990073771178553966958679214251321737031580914803826085559490884974437124824987092161969831494300315597716701145320217538269689045472636372588790364132245545013536565661561812372580611694065180525641686539366016659555777436549136066998652806949149507723563170856166758278855082443890279182207181300299371201041714559559711980673857515100818249250304016992864386372201442638735877541026370460337100153260440090278516112127072304964287545574061346861838640985116233582022452074511568261349395299803887720809552480293555435959462934275605912110872112995095811612117309891173176169156286540333436725727492922814656416393551283392747982905303211453261640021800381026506222027187423589772212401864987447487424359188205091135211346327372959497590788847903586207536857735889144553046042806304699154049166475993325789188534719882219108815051764706028147984148810149026483302357542494199241952938725164459739032626334614275869103872643881709753568269138525143998779605966828249075250509539772589613191062291647484458409511403101205948055356490177239066481675892982386347578895050697761669272441123107451204186294043565094308952900518738017724733826748321418500381627911842979038390831304896804083347625589911162120047358021810672048042687995174640338880948853561349202494176006877394871685634264097186966789359152211397733065305099035215105364150938927785254638585497980303304276966576201877996587411107408518196076517298144985736738215773296348532080284933623853267754127219006721431785926883383139650163746869924394043695457015657813394641305350977889129334192006275128153360202755947124996012032467769965815966474860289046138728021981454317676626940354398542284434662508150865888085476251256223576664893688237627372645191700061909788204118502438445765242128753397798268240194600266103298566555870449358301814873222082826673565559920451356843550467626238987317735797008191324826540253601280175564908368355552292270813339987893431409512214578101103249268650236688994000094424329253332919241036451103275954774760233751951408949336410791849407882150685016240554714668493197552837496918090976050151654)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [10000653009450067488450919322270288235181426378082488395886093163433945037559470929337935381005020802757439508,40242836246230734425824275767734294,11630811632073368033059069804889837660483778888887090890665842784328920922199824173718171569096665088843160434951710648366759836897095710,32453598597003619371112797466505247,329669314529127012266628415243154862112,5497684389614504520429915387740333957893152468334447491479453617822637556526280846502917982355957251711375412290262249506,21238955118096563542440765099849067441022891054402748389840598944203331992027040785158496784932730377491559817034047972028451,121244073073700176494993113067076547149071645303298499895442413564810479051740668306106396523901130988694122532,122858696099357186839167130977369216355392427055672969806553676107738872756506961610987689585290659472028577829,1392033866180739490706090189348569198316989567555454744691295994322824332356102961301146227302051814144366531309002705385134019948583,5588459220407308986003034986980498992890808827024394115209431056051492315945470482920631233058465593467936556467458519081,111085796596734049820500610034069332601590156882958506469208108,287712713940629570210374667662323139829575735441889126670322388450988137401624316894213305318906771073323504607102963788728610867,123702703590041533155439913066840384349605562971686897260089108800633260374907524020357456412835185724680679494,1047492174452158488744142141953711916925682687934599133436285502529207601708107468728265982393741860828030487867465,8497327532225452076119757904228898433573428521349192351062203064759018100322017506752117729542240018931310276777193548,1393956766030548554288823487606609003425945,1037271317163283740440502029400406919666856936036041888798785107897350624987845889547056442501788642102253730246962,4671993068141093684335361406341390932017773030243213823148924649250949835594181552537684517628367380773310655879431891919418011970,1037271317131926766536367122396484722182543717481750125358967372221099428030808692295454900866913714461591233212742,1037271317131926766536411939674640986161404996703591400865264634465916998522812905924834036749508550760924138549751,1037271317131926766536367122396484722182543717481750125358967372226945523804909115693187727242336608420709278003707,313496047049560163867080275242889910116588438134870686248343948407990738996552556538472200468118535566467630025887317138433815888449876479]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1801429093095846656391073536057332022273706248131790522666419057144669361469170272448084316439557104147284878126883650089000818002014545281430675586316945987701891193345948978548899609087273503357895975253523640061224100928604133862194366602971993737072703475219266107806879847778037923947476393032085731731432057992959769500386854550189779028384683856651360015128057969252352571959603002706668371693178410809781439508117157853478291372288543263234774481548597084443481634381294552585355558490487856162523439771214401202668436058524558574891899700427324783592618474995780572021013652960123756991416371268816703601384750631931349773939759531258624975212798344992731068995554478032329599830930819853281624218366587645654136982459294528825796432506366071063524218118099972485251413303471547202615109299256525811536585635208193955697658881930499492515691286185222064566364187919137927747415645731993040183349939845011370451335490887254621576407791990478513598613338973580759777259110772264620547265065718499963429264622547327379178812723713693902264582461746546247640373829957224417332625226038510589573314975257462389504599438540731524407849442079671236249535585242630420027094339029128512652875854768501898980214879726740224974372972063626063955958635532587118023141555962674291118817083792432774195672899290857102216590452805631770080608192850124894289601127551438585577088988017593138563879133017243023160120552575464883738738659714328892426688581867655142147834998170985398039486979418167326476293816858295372829665179433610025560039659914333482953244534581663368758494681779817380773114560402351372731784898859406957446704803640296213514991940481514555088787900576655252407591697037744540251658348907542188817717349337823623643410240813808286360901638066573351297574780246099398280157301253499681306994387502264196984328075480000689313362283666131735185698771227905457670577096854506374820137201795685451985665869982852804284149577764765304121770713841083823890802678714888560858235729087935528184974527403992428656397854976831624863396238516561937503109079559938432598440121060911394533418390363648076653151176683572676665533826422950566646234702647210036303527207447227474183561677311147370251936768673301363316249600348120009188681377873054795520627894166381532454405112001491911457276743279819447558691798726767552346662883170243104284563982797323183404948828700987190321590558572924121761194827425587849983909739991257551125937695408818025511931723374501022565998458228443543498274995987023391341375031728888929204578273759895670836821074465336913416421825606793643087780748206878110152052272463962564240695161310698618241391595131573955016761847589248749343785816892100237177614245050187359507570026965976645065999340188514992955561814157389612822114034876045254487027062812843914236377616576582397154180443171336296727745932052409652408016507616128987640736450355101399188078621429899921106018191404878390184360282329730584)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1392043343823048262086440831487410618944166164607490454797201606184416211260684450359221262893646533829809716517934876392777255596619,309096766336340467588201691080633516698555560335847000860240814410463985833164884393251220988750589177130492597744261,1057713031790308716402985243251516655469724211273010031970013471304167037736660690211883512911444403933814049583759,37731153547163842867725075406629526960684603138499789986073218149377945969661711518111770688697528889681794675409,68026454319461856524949166664490735298172379464159319373051657408090875924170104099005830764642162589925228332464606393042,4605853704487773864973949896589079931834553561763539776498309414086634604660598072552427694279692326543667923,8247370153136366593963024306036716794102713610652437305474913236394332016242479557813166717246287602595227003015770836,1017130215942058372773986936798419367835769863942312374147781644849239203431425811339074750644870342905756668506837,4605853704487773787564096118973323690260200705937982902412570297861162592928719037679151793532635916605174486,309093609858366203780040442369998704658112098359483625666446011806647209476091243111438923439218985121741615680041688,65756898762549534522324628018128441907905252109964406671684527169794938865677396981050369072388265541232545578571582780123,2592645888590085518429598807702832161816813825281238955434745819082426564698482894778482970705996690333295463727534027565,2532094851959735923448133366472595704646173215116129343127948349279107621571365146169317214373256272644623227037463720756,169926009055266051111583275066964013466429390570734221764074218056985392133313349768206326573628025449180181808830441277786010525,37731153547163842867725075406629467671516410843941602010742300425128348339782573357523621236351110156745370088370,169926009055266051111583275066964013466429390570734221764074218056985392133313349768161725084560435538079668493872875580216685492,20742921027254156629831942757197755550101243966154079805184854235445808195295112183291419119915672387904280057661770212422586,8664785156279420608118105387097613202790987025509975175279441033819954053007697655462062070665249229730274388866085874,309093609858366200772403817731108599165062437633569603672000925037753368371321868958490391592278784918960663995462643,1393956765462334046033245729204412587684853,93417811408917447553914628263893806880760798604755060832397622833676980102012399454177496930311612456692209831643247179743243301213496783868,37397938760310606092044762098996979956264547697259311874400902629907951298273174698544121697799074934258106834612259521521621452043263]
def s18 := Replay.carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 6346136142556346785783528276680862260636387205295137076629441096972360834703370844603151096042989672798222743705719550167155132603126899026700930310058962087782085933412368417902213174888626234498726946273427031854916675502039482413854746722764292567311613768804963679995862999092861879453896905247998350797178551379448773161114861312656489164819173096778751685729197780181256221696693457940310685293737576879293461229004037080930579060085863691613602122493860183458047245997785033175424478549992940345881823834251663843764186702209042806768861379607075430159198846786560584132012095518142844327520411490034503784067519904429959287765241242811570623265741420877922973293511643794998443355069907786956642451790750975717670437885790739675076975362030785903368156962261862352916943089566941629738816991880431131428453888050275162801906992292822308591455897508765200970535853107502167750417713838248362281732097029753358721125633154908083347947293488039070776095632605596812658734243385337120858251589225617681422339827079401576083093205627715711093402172804068992207650005909922113836937658524056181558877594571612390520271289464435322592546769018689051589981494126586160373290179704294821818593011663669661662172009345148493297055000249021023727026620282671267880731354005532595282063969590935137345875872538453573775496288741072974928885685096779208120471361187353008721976898407748171317293240852981262914636157382533865514052125454586646033227599389360938026850515975403620826738257828932897817891683977650312661538241995640371710445441060954124645210005536254836353697292835064827151293603733786015297308364111152345626244522607525142857220132224655182851746884382742622085802829335167387719225703982781553176381256194018736857871255230559472484853776775103250784434705737684592258018153244153281050686727322299185061651288253841287143609706400076368806743420989023961923378728489889298585391075670674761556901341358230950511560261844630594071823991015294770441182751429019995275624946453006290319182798694143328418667318756833027734175078962437443205633537899314753614917144989326395915227481829378938876876721052687841446967959910568915208898389500896755619063096562153162587191753961381363066753692927546041055859739480733246917708950168151545978057257739593631780487846460018820453569584448617392479117862974690663093222170891568595508115563764761879590380834453448839516073554222026207809876736028447009352945654851050756484770859625747005513327861702803952160124065229197921433325819974256416897453627029369722016858350000969105704942845874097481344435361776505464320581369411675836996033371436898481793095894601687795751987070902129758290739957771342744636977145813748288449396721612662589715170887360010333729718464317680279037851750564089292227430470813977458610766630792773363472556155951035209935399132873017312439654214892108034948185129434606316184453882165341816985872102027711184754856207086055354932116643575814812368110075750974717037667725645407425381345063230448340376)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [562238001036105198677257827023110802033715906486570178517159460188130199007412292935732287446694670480708]
def s19 := Replay.carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 325 s18 13312 (Replay.Compact.unpack 325 13312 9170085998210781674605237785163154660915587670959443693406852056177928100794639770159443803437680053791724845805755539196188586118143596844186448704654301600499254125220037658438756593656811545044791464293702393496578884125678110424449060543185686225767918411642065441300474769190567284286758835892555216850205186972241866619452966560747921250419908374216554706822523158717654357191488034117673396706689664915233132935624687561290782583247211042949149463149396455921295287262873581911780895239497262451640440731446232153664657774714013979522659046457391796586793449530942964919680707486477203323540925231576504001793645737138338272047005345196230685755335803040470420052956072152166329172562693270730399868096007655101408607511893781662900442847745577801324197373825893355449683581674352547164308457271983731277701011791378635644548624781451293950467794596492420783755571758923141848318238651167810243808491281923913320474688407920897806653692836971930976305654667718084349492327601017167415289329670885257943930427412243579060437312111785044951856767353190845299646353526628129306812469657436827933861147647167595647377680777525399942493543485797596537093771203729123009249163766654289095122726902585439586635907685745485250569378916840062183301803085694731251979952115056736162424717268138808853564490928113787882838965585605620737612489828363396686340640327680195994547116351040722655192994780828255368606952443396323269463894306060448234512996442492791157172409625529202733599746851599473457034254498017925108411405997351463773402743880052121655695695793328889577870179314961311507890030742844220265999799447781561115908990213202739166384903417390704283747862116564420400917064753518848367100571143830172897394290029155996220712701833429590303351865268449755867710081139639724161629747835590866692055715069863055266108262172044041901598593373617972)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503058265623489504920008714795174617371022978479816099467356568356389512 := by
  have h := step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))) 13636
  rw [show get s19 13636 = 3618503058265623489504920008714795174617371022978479816099467356568356389512 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503058265623489504920008714795174617371022978479816099467356568356389512)
    (b1 : f 1 = true)
    (b3 : f 3 = true)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b36 : f 36 = false)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b52 : f 52 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b70 : f 70 = false)
    (b72 : f 72 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b80 : f 80 = false)
    (b86 : f 86 = true)
    (b87 : f 87 = true)
    (b88 : f 88 = false)
    (b90 : f 90 = true)
    (b102 : f 102 = false)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503058265623489504920008714795174617371022978479816099467356568356389512 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503058265623489504920008714795174617371022978479816099467356568356389512 : Nat).testBit z.val → z.val=3 ∨ z.val=7 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=45 ∨ z.val=53 ∨ z.val=72 ∨ z.val=99 ∨ z.val=103 ∨ z.val=105 ∨ z.val=123 ∨ z.val=131 ∨ z.val=140 ∨ z.val=145 ∨ z.val=153 ∨ z.val=155 ∨ z.val=160 ∨ z.val=173 ∨ z.val=175 ∨ z.val=176 ∨ z.val=181 ∨ z.val=204 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b3,b4,b12,b13,b22,b26,b36,b49,b51,b52,b61,b65,b70,b72,b76,b77,b80,b86,b87,b88,b90,b102,b112,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have b3 : plus l z d 3 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 3 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j2.mpr trivial)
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
  have b36 : plus l z d 36 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 36 = true ↔ (∃ i,(z i).2.val=35 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j13.mp (eq.mp a))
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
  have b52 : plus l z d 52 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 52 = true ↔ (∃ i,(z i).2.val=51 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 51 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j12.mpr trivial)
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
  have b70 : plus l z d 70 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 70 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 5 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j6.mp (eq.mp a))
  have b72 : plus l z d 72 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 72 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 7 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j9.mpr trivial)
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
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j7.mp (eq.mp a))
  have b86 : plus l z d 86 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 21 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 21 1) (portPin (p:=z) (d:=d) (t:=l) hp 21 1 ins (by decide))
  have b87 : plus l z d 87 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j10.mpr trivial)
  have b88 : plus l z d 88 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 88 = true ↔ (∃ i,(z i).2.val=23 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j11.mp (eq.mp a))
  have b90 : plus l z d 90 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 25 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 25 1) (portPin (p:=z) (d:=d) (t:=l) hp 25 1 ins (by decide))
  have b102 : plus l z d 102 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j5.mp (eq.mp a))
  have b112 : plus l z d 112 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 112 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j8.mpr trivial)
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
  exact block27 (plus l z d) result b1 b3 b4 b12 b13 b22 b26 b36 b49 b51 b52 b61 b65 b70 b72 b76 b77 b80 b86 b87 b88 b90 b102 b112 b113 b125
