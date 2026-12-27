import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 114912724066449)) (leaf 58384737)) (.fork (.fork (leaf 4522395) (leaf 792339658304644127970357018656)) (leaf 478275953455))) (.fork (.fork (.fork (leaf 4342045) (leaf 137997098901595)) (leaf 443643552467)) (.fork (.fork (leaf 55794309) (leaf 1208304440598833875863278780520)) (leaf 69825364353055)))) (.fork (.fork (.fork (.fork (leaf 7129) (leaf 130307497500845)) (leaf 48051224604)) (.fork (.fork (leaf 53959077) (leaf 1049843277800703140339202981928)) (leaf 56630687948871))) (.fork (.fork (.fork (leaf 4440501) (leaf 140204578398331)) (leaf 462973264647)) (.fork (leaf 57072417) (leaf 96217938911367))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,(endC h 47 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 8 16 5 (by decide +kernel))⟩,⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 13 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 21 42 6 (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 123709890928845)) (leaf 42686259806)) (.fork (.fork (leaf 4972718) (leaf 935920755438411884356153589818)) (leaf 35738356211759))) (.fork (.fork (.fork (leaf 4407763) (leaf 138004616012003)) (leaf 455590388467)) (.fork (leaf 56351433) (leaf 85218258296859)))) (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 134705544077493)) (leaf 53286355050)) (.fork (.fork (leaf 54893079) (leaf 1124119076801887445821395845190)) (leaf 67626072694811))) (.fork (.fork (.fork (leaf 4473317) (leaf 141304224768245)) (leaf 470624609051)) (.fork (leaf 57842559) (leaf 103915996946493))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,(incC true 26 52 8 (by decide +kernel))⟩,⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 30] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 120409073868827)) (leaf 39192829977)) (.fork (.fork (leaf 4538785) (leaf 841863304062557166928214392852)) (leaf 33538661785629))) (.fork (.fork (.fork (leaf 4407711) (leaf 138003407790235)) (leaf 452503003883)) (.fork (.fork (leaf 56122029) (leaf 1267728283084202655529647472768)) (leaf 69826975162455)))) (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 132506789159081)) (leaf 51004375112)) (.fork (.fork (leaf 54532587) (leaf 1074605100974805312646807699506)) (leaf 62129856897071))) (.fork (.fork (.fork (leaf 4456895) (leaf 141303419363537)) (leaf 466060649233)) (.fork (leaf 57449295) (leaf 99517815234611))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 14 28 5 (by decide +kernel))⟩,⟨⟨(monoC true 19 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 35 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 128, 104] (by decide)) (by decide +kernel))⟩,(incC true 23 47 7 (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 127008827564131)) (leaf 44025258081)) (.fork (.fork (leaf 53002939) (leaf 990414902064898750246649135120)) (leaf 51132995575837))) (.fork (.fork (.fork (leaf 4424137) (leaf 139100905971885)) (leaf 458677773053)) (.fork (leaf 56711925) (leaf 91819355463811)))) (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 136904298930377)) (leaf 437468783299)) (.fork (.fork (leaf 55253571) (leaf 1143928535577249675705230409806)) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4489713) (leaf 698225385127853240133640929290)) (leaf 473846227747)) (.fork (leaf 58383297) (leaf 109412615250051))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 2 4 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,(incC true 18 37 7 (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,(incC true 4 8 3 (by decide +kernel))⟩,⟨⟨(monoC true 14 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 118211393151111)) (leaf 58399683)) (.fork (.fork (leaf 4522497) (leaf 822024830477183337389646970892)) (leaf 13745036271621))) (.fork (.fork (.fork (leaf 4358525) (leaf 138001260044443)) (leaf 448207512287)) (.fork (.fork (leaf 55958169) (leaf 1242968575345848894931856703606)) (leaf 69825498701911)))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 132505178579089)) (leaf 49796268086)) (.fork (.fork (leaf 54352341) (leaf 1064685864255900868649226977326)) (leaf 62126769446957))) (.fork (.fork (.fork (leaf 4440549) (leaf 140204713140347)) (leaf 464449839883)) (.fork (leaf 57252663) (leaf 97318524526761))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(monoC true 31 11 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 11 22 6 (by decide +kernel))⟩,⟨⟨(monoC true 18 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,(incC true 22 44 6 (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 124802288115811)) (leaf 43219853397)) (.fork (.fork (leaf 5021876) (leaf 980510172086854270676569718796)) (leaf 47832447000599))) (.fork (.fork (.fork (leaf 4407803) (leaf 138005018599603)) (leaf 457066963705)) (.fork (leaf 56515293) (leaf 87421576536091)))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 136901614280873)) (leaf 54494462076)) (.fork (.fork (leaf 55073325) (leaf 1129071441495734758279360872520)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 4489627) (leaf 141304358985951)) (leaf 472235418401)) (.fork (leaf 58039191) (leaf 105015642808479))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 41 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 25 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(monoC true 21 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel))⟩,(incC true 27 55 9 (by decide +kernel))⟩,⟨(monoC true 29 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 123709085556881)) (leaf 41743278143)) (.fork (.fork (leaf 4555259) (leaf 871577492225609516479488327712)) (leaf 35737953542169))) (.fork (.fork (.fork (leaf 4407735) (leaf 138004481400955)) (leaf 454113813233)) (.fork (.fork (leaf 56187573) (leaf 2431034422976244434814670925645829369170640906)) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 133606032564323)) (leaf 51944013910)) (.fork (.fork (leaf 54712833) (leaf 1084509830362490931464203714614)) (leaf 67623924949019))) (.fork (.fork (.fork (leaf 4456961) (leaf 141304224686305)) (leaf 467537224469)) (.fork (leaf 57645927) (leaf 101717107974313))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel))⟩,(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 15 31 6 (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 24 49 7 (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 130303738617901)) (leaf 45501833335)) (.fork (.fork (leaf 53746059) (leaf 1030033819615609697566438064160)) (leaf 53332555702301))) (.fork (.fork (.fork (leaf 4440461) (leaf 139105067163771)) (leaf 460288582399)) (.fork (leaf 56892171) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 4325687) (leaf 136905372803241)) (leaf 442032743119)) (.fork (.fork (leaf 55433817) (leaf 1158785629363652716749034913876)) (leaf 68727732019293))) (.fork (.fork (.fork (leaf 4506025) (leaf 747749031476021552104815771662)) (leaf 475457037097)) (.fork (leaf 58384705) (leaf 113809185431687))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel))⟩,(incC true 7 14 4 (by decide +kernel))⟩,⟨⟨(monoC true 15 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel))⟩,(incC true 29 59 11 (by decide +kernel))⟩,⟨(endC h 31 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 118208171532423)) (leaf 58384765)) (.fork (.fork (leaf 4522453) (leaf 792339658304644129070137147440)) (leaf 7147429601283))) (.fork (.fork (.fork (leaf 4358465) (leaf 137997233119323)) (leaf 447939044063)) (.fork (.fork (leaf 55827081) (leaf 1223161534459014884902752075886)) (leaf 69825364418639)))) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 132503030833321)) (leaf 48453926946)) (.fork (.fork (leaf 54319569) (leaf 1054795642494563965795006758954)) (leaf 61029808201775))) (.fork (.fork (.fork (leaf 4440525) (leaf 140204578791547)) (leaf 463241732871)) (.fork (leaf 57105189) (leaf 97318389293101))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel))⟩,(endC h 61 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 11 22 4 (by decide +kernel))⟩,⟨⟨(monoC true 17 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 123710025162911)) (leaf 42951385169)) (.fork (.fork (leaf 5014111) (leaf 945862961526514563876414799934)) (leaf 40133852209157))) (.fork (.fork (.fork (leaf 4407791) (leaf 138005018271867)) (leaf 455858856691)) (.fork (leaf 56482521) (leaf 85218258542619)))) (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 135802505322647)) (leaf 53823291506)) (.fork (.fork (leaf 55040553) (leaf 1129071441495703231432567619656)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 4473337) (leaf 141304358969585)) (leaf 470893077275)) (.fork (leaf 58006419) (leaf 105014032031895))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 16 32 8 (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide)) (by decide +kernel))⟩,(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 13 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(incC true 26 52 10 (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 123709085196433)) (leaf 40669405231)) (.fork (.fork (leaf 4555177) (leaf 846815668756404478836625522710)) (leaf 35736342749209))) (.fork (.fork (.fork (leaf 4407727) (leaf 138003542139035)) (leaf 452771472107)) (.fork (.fork (leaf 56154801) (leaf 1267728283084220674326203465856)) (leaf 72019286728707)))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 132507057627309)) (leaf 51407077454)) (.fork (.fork (leaf 54680061) (leaf 1084492905179650891422031331382)) (leaf 65428391780451))) (.fork (.fork (.fork (leaf 4456945) (leaf 141303956250849)) (leaf 466329117457)) (.fork (leaf 57613155) (leaf 100615985488007))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩,⟨⟨(monoC true 19 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 38 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 23 47 9 (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 655) (leaf 128108474425541)) (leaf 44964896879)) (.fork (.fork (leaf 53565813) (leaf 1015176725534081272640691126410)) (leaf 53330676293657))) (.fork (.fork (.fork (leaf 4424193) (leaf 139105066770555)) (leaf 460020114175)) (.fork (leaf 56859399) (leaf 95111044505643)))) (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 136904835899561)) (leaf 440556167885)) (.fork (.fork (leaf 55401045) (leaf 1153833264669805403740172337234)) (leaf 68727060930605))) (.fork (.fork (.fork (leaf 4497955) (leaf 737863646672391243276268879882)) (leaf 475188568873)) (.fork (leaf 58384685) (leaf 112711552868493))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (bothC h 54 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 19 38 6 (by decide +kernel))⟩,⟨(monoC true 23 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(incC true 6 13 4 (by decide +kernel))⟩,⟨⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(incC true 29 59 9 (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 119311039013063)) (leaf 38521659407)) (.fork (.fork (leaf 4538769) (leaf 822053845287203943693542785036)) (leaf 29140078338053))) (.fork (.fork (.fork (leaf 4407687) (leaf 138001394393243)) (leaf 451026428647)) (.fork (.fork (leaf 55990941) (leaf 1252872095844639916863203786938)) (leaf 69826572574823)))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 132505178595473)) (leaf 50467438656)) (.fork (.fork (leaf 54499815) (leaf 1064700371882249584611597336622)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 4456873) (leaf 141302345474257)) (leaf 464718308107)) (.fork (leaf 57285435) (leaf 99513654517813))))) :=
  ⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 13 26 5 (by decide +kernel))⟩,⟨⟨(monoC true 18 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 128] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 643) (leaf 125908377215173)) (leaf 43756789853)) (.fork (.fork (leaf 5218508) (leaf 990414902064831194602836918288)) (leaf 48930482233353))) (.fork (.fork (.fork (leaf 4424105) (leaf 138005152948451)) (leaf 457335431929)) (.fork (leaf 56548065) (leaf 89619258433539)))) (.fork (.fork (.fork (.fork (leaf 4309293) (leaf 136903762043081)) (leaf 435857973953)) (.fork (.fork (leaf 55220799) (leaf 1138976170883411369896696709196)) (leaf 68725718556749))) (.fork (.fork (.fork (leaf 4489643) (leaf 141304358985975)) (leaf 473577759523)) (.fork (leaf 58203051) (leaf 109411004637315))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bothC h 45 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 37 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 17 35 8 (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,(incC true 28 56 8 (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 585) (leaf 123709085573265)) (leaf 42548682827)) (.fork (.fork (leaf 4563499) (leaf 911196409186092210184163819568)) (leaf 35738356146207))) (.fork (.fork (.fork (leaf 4407751) (leaf 138004481728683)) (leaf 455321920243)) (.fork (leaf 56318661) (leaf 85216110813211)))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 134702322065461)) (leaf 52615184480)) (.fork (.fork (leaf 54860307) (leaf 1104319288916514748262704857150)) (leaf 67624193450011))) (.fork (.fork (.fork (leaf 4473257) (leaf 141304224751857)) (leaf 467805692693)) (.fork (leaf 57809787) (leaf 103915459813421))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel))⟩,(carry (bothC h 36 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,(incC true 16 32 4 (by decide +kernel))⟩,⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,(carry (missingC h 47 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 87, 127, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩,⟨(monoC true 28 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 130303739125805)) (leaf 47245819920)) (.fork (.fork (leaf 53926305) (leaf 1049828770395719859609753681960)) (leaf 53332555767885))) (.fork (.fork (.fork (leaf 4440475) (leaf 140200551768223)) (leaf 461630923525)) (.fork (leaf 56924943) (leaf 96211495673899)))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 136905775308983)) (leaf 443375084243)) (.fork (.fork (leaf 55761537) (leaf 1193447346517305449837751713954)) (leaf 69823350956063))) (.fork (.fork (.fork (leaf 4506085) (leaf 767577832769376733023948816406)) (leaf 476799378221)) (.fork (leaf 58384725) (leaf 114912455614661))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel))⟩,(incC true 20 41 7 (by decide +kernel))⟩,⟨(monoC true 23 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel))⟩,(incC true 8 16 3 (by decide +kernel))⟩,⟨⟨(monoC true 17 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 117111747322053)) (leaf 58384753)) (.fork (.fork (leaf 4522421) (leaf 792339658304644129070137147424)) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4342113) (leaf 137997233119291)) (leaf 443777786579)) (.fork (.fork (leaf 55810695) (leaf 1223161534422098876556561989742)) (leaf 69825364418591)))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 131404458745903)) (leaf 48185458718)) (.fork (.fork (leaf 54303183) (leaf 1049843277800734667185862017064)) (leaf 57731273482279))) (.fork (.fork (.fork (leaf 4440517) (leaf 140204578660475)) (leaf 463107498759)) (.fork (leaf 57088803) (leaf 96218610196615))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel))⟩,(endC h 55 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩,(incC true 8 16 6 (by decide +kernel))⟩,⟨⟨(monoC true 17 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 21 42 7 (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 123710025097375)) (leaf 42817151055)) (.fork (.fork (leaf 5014110) (leaf 940910596906454227163330347068)) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 4407779) (leaf 138004750229731)) (leaf 455724622579)) (.fork (leaf 56367819) (leaf 85218258313243)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 134706081079523)) (leaf 53689057392)) (.fork (.fork (leaf 55024167) (leaf 1129071441200555326253214793800)) (leaf 67626206978075))) (.fork (.fork (.fork (leaf 4473321) (leaf 141304358969569)) (leaf 470758843163)) (.fork (leaf 57990033) (leaf 103916265447477))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel))⟩,(carry (bothC h 38 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 16 32 7 (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel))⟩,(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 13 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 29 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 123705863954577)) (leaf 39729766433)) (.fork (.fork (leaf 4538825) (leaf 846815667870933741150711365654)) (leaf 35736342732825))) (.fork (.fork (.fork (leaf 4407723) (leaf 138003407855771)) (leaf 452637237995)) (.fork (.fork (leaf 56138415) (leaf 1267728283084220669928156954752)) (leaf 72018749857795)))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 132506789388457)) (leaf 51272843340)) (.fork (.fork (leaf 54663675) (leaf 1079557465668652625655670014100)) (leaf 65427854876743))) (.fork (.fork (.fork (leaf 4456905) (leaf 141303956119769)) (leaf 466194883345)) (.fork (leaf 57465681) (leaf 99517816021045))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,(carry (bothC h 15 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 14 28 6 (by decide +kernel))⟩,⟨⟨(monoC true 19 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(incC true 23 47 8 (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 128108474212521)) (leaf 44562194537)) (.fork (.fork (leaf 53188935) (leaf 1000319630567095617528907464724)) (leaf 53328528777241))) (.fork (.fork (.fork (leaf 4424165) (leaf 139105066262651)) (leaf 458812007165)) (.fork (leaf 56728311) (leaf 92918464454791)))) (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 136904835670185)) (leaf 440421933773)) (.fork (.fork (leaf 55384659) (leaf 1153833264669796396540917596242)) (leaf 68726792233005))) (.fork (.fork (.fork (leaf 4489729) (leaf 703197093815532109814848192524)) (leaf 473980461859)) (.fork (leaf 58384669) (leaf 110512261111943))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bothC h 51 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(incC true 18 37 8 (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(incC true 6 13 3 (by decide +kernel))⟩,⟨⟨(monoC true 15 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(endC h 13 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 119310502125765)) (leaf 38118957065)) (.fork (.fork (leaf 4530727) (leaf 822053845287203942044074016780)) (leaf 18143619768329))) (.fork (.fork (.fork (leaf 4366867) (leaf 138001260109979)) (leaf 450892194535)) (.fork (.fork (leaf 55974555) (leaf 1247918824308831417896466317432)) (leaf 69826438291503)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 132505178579145)) (leaf 50064736314)) (.fork (.fork (leaf 54483429) (leaf 1064700371365736244199323451438)) (leaf 62127843434573))) (.fork (.fork (.fork (leaf 4456849) (leaf 141302345441441)) (leaf 464584073995)) (.fork (leaf 57269049) (leaf 99509896388659))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel))⟩,(carry (bothC h 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 13 26 4 (by decide +kernel))⟩,⟨⟨(monoC true 18 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)) (by decide +kernel))⟩,(incC true 22 44 7 (by decide +kernel))⟩,⟨(monoC true 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 125907840344261)) (leaf 43488321625)) (.fork (.fork (leaf 5218380) (leaf 990405230067978467210733617168)) (leaf 48929945346057))) (.fork (.fork (.fork (leaf 4424081) (leaf 138005018599635)) (leaf 457201197817)) (.fork (leaf 56531679) (leaf 88521357615255)))) (.fork (.fork (.fork (.fork (leaf 4309291) (leaf 136903762026697)) (leaf 54628696190)) (.fork (.fork (leaf 55204413) (leaf 1138976170883397857448144502860)) (leaf 68725718556701))) (.fork (.fork (.fork (leaf 4489633) (leaf 141304358985967)) (leaf 472369652513)) (.fork (leaf 58186665) (leaf 107211444477955))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩,(incC true 17 35 7 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 14 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 123709085556937)) (leaf 42280214599)) (.fork (.fork (leaf 4555265) (leaf 871577492225609516479488393248)) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4407743) (leaf 138004481663099)) (leaf 454248047345)) (.fork (leaf 56302275) (leaf 85214231765019)))) (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 133606435217507)) (leaf 52212482138)) (.fork (.fork (leaf 54843921) (leaf 1104319288916514748262704726078)) (leaf 67624059232283))) (.fork (.fork (.fork (leaf 4465183) (leaf 141304224751841)) (leaf 467671458581)) (.fork (leaf 57662313) (leaf 102815008776219))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(monoC true 20 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 44 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel))⟩,(incC true 24 49 8 (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 130303738880045)) (leaf 46843117578)) (.fork (.fork (leaf 53762445) (leaf 1030033819615609698666218192928)) (leaf 53332555767837))) (.fork (.fork (.fork (leaf 4440469) (leaf 139105067229307)) (leaf 461496689413)) (.fork (leaf 56908557) (leaf 96211495673871)))) (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 136905641205941)) (leaf 442166977231)) (.fork (.fork (leaf 55450203) (leaf 1188490447982663666200514658400)) (leaf 69823216607263))) (.fork (.fork (.fork (leaf 4506027) (leaf 747768376060022817247728025614)) (leaf 476665144109)) (.fork (leaf 58384717) (leaf 113812943986823))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 20 41 6 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 7 14 5 (by decide +kernel))⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)) (by decide +kernel))⟩,(incC true 30 61 9 (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 118210990497927)) (leaf 58384767)) (.fork (.fork (leaf 4522489) (leaf 817101480593356630685620125706)) (leaf 11545476112387))) (.fork (.fork (.fork (leaf 4358523) (leaf 137997233135739)) (leaf 448073278175)) (.fork (.fork (leaf 55941783) (leaf 1228109365533442170262822191216)) (leaf 69825498701855)))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 132505178546321)) (leaf 49259331630)) (.fork (.fork (leaf 54335955) (leaf 1059748007188411278803332268172)) (leaf 62125695688749))) (.fork (.fork (.fork (leaf 4440533) (leaf 140204578857083)) (leaf 464315605771)) (.fork (leaf 57236277) (leaf 97318390276241))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(endC h 62 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨⟨(monoC true 18 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 124801751244899)) (leaf 43085619283)) (.fork (.fork (leaf 5021748) (leaf 965653078595662189055595044870)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 4407799) (leaf 138005018534011)) (leaf 456932729593)) (.fork (leaf 56498907) (leaf 87420906365063)))) (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 135802505322675)) (leaf 54225993848)) (.fork (.fork (leaf 55056939) (leaf 1129071441495734758279226654792)) (leaf 68723570810925))) (.fork (.fork (.fork (leaf 4489617) (leaf 141304358985919)) (leaf 472101184289)) (.fork (leaf 58022805) (leaf 105014166282395))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 25 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 17 35 5 (by decide +kernel))⟩,⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide)) (by decide +kernel))⟩,(carry (missingC h 59 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 13 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,(incC true 27 55 8 (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 123709085524113)) (leaf 41206341687)) (.fork (.fork (leaf 4555249) (leaf 871577492225609515379708264480)) (leaf 35737416622125))) (.fork (.fork (.fork (leaf 4407731) (leaf 138003676356763)) (leaf 453979579121)) (.fork (.fork (leaf 56171187) (leaf 1267728283084220674327277207680)) (leaf 72020360470531)))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 132507057823917)) (leaf 51809779796)) (.fork (.fork (leaf 54696447) (leaf 1084509830362490931463398277174)) (leaf 67623924883483))) (.fork (.fork (.fork (leaf 4456953) (leaf 141303956250857)) (leaf 467402990357)) (.fork (leaf 57629541) (leaf 100616656707719))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel))⟩,(carry (bothC h 26 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 15 31 5 (by decide +kernel))⟩,⟨⟨(monoC true 19 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 41 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 657) (leaf 129207986053219)) (leaf 45099130993)) (.fork (.fork (leaf 53582199) (leaf 1025081454921766890906921844766)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 4432411) (leaf 139105067032699)) (leaf 460154348287)) (.fork (leaf 56875785) (leaf 95119231787051)))) (.fork (.fork (.fork (.fork (leaf 4325661) (leaf 136904835899593)) (leaf 441898509007)) (.fork (.fork (leaf 55417431) (leaf 1158785629363652716749034520660)) (leaf 68727329169461))) (.fork (.fork (.fork (leaf 4506001) (leaf 742796666782183246296282071052)) (leaf 475322802985)) (.fork (leaf 58384695) (leaf 112713163448397))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 19 38 7 (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,(incC true 7 14 3 (by decide +kernel))⟩,⟨⟨(monoC true 15 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩,⟨(endC h 26 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 120407194820635)) (leaf 39058595863)) (.fork (.fork (leaf 4538779) (leaf 841863303177095435342177665044)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 4407707) (leaf 138001528610971)) (leaf 452368769771)) (.fork (.fork (leaf 56007327) (leaf 1267728283010415679234809266304)) (leaf 69826975162423)))) (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 132506252353681)) (leaf 50601672770)) (.fork (.fork (leaf 54516201) (leaf 1064700371882249584611865968782)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4456879) (leaf 141303419314385)) (leaf 464852542219)) (.fork (leaf 57432909) (leaf 99517413531813))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)) (by decide +kernel))⟩,(incC true 22 44 9 (by decide +kernel))⟩,⟨(monoC true 26 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 125908377247941)) (leaf 43891023967)) (.fork (.fork (leaf 5218911) (leaf 990414902064898750246514917392)) (leaf 48934106603545))) (.fork (.fork (.fork (leaf 4424109) (leaf 138005287166179)) (leaf 458543538941)) (.fork (leaf 56695539) (leaf 91818818592899)))) (.fork (.fork (.fork (.fork (leaf 4309295) (leaf 136903762043093)) (leaf 437334549187)) (.fork (.fork (leaf 55237185) (leaf 1143923699357457876775989264462)) (leaf 68725987057693))) (.fork (.fork (.fork (leaf 4489697) (leaf 693292364427837485998026178580)) (leaf 473711993635)) (.fork (leaf 58219437) (leaf 109411541508227))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 18 37 6 (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(incC true 4 8 2 (by decide +kernel))⟩,⟨⟨(monoC true 14 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(incC true 28 56 9 (by decide +kernel))⟩,⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 123709622493385)) (leaf 42682916941)) (.fork (.fork (leaf 4972590) (leaf 911196409186092210184164016176)) (leaf 35738356211743))) (.fork (.fork (.fork (leaf 4407759) (leaf 138004481728715)) (leaf 455456154355)) (.fork (leaf 56335047) (leaf 85216110829595)))) (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 134702591025205)) (leaf 52883652708)) (.fork (.fork (leaf 54876693) (leaf 1119161876109595754168954421316)) (leaf 67626072629275))) (.fork (.fork (.fork (leaf 4473315) (leaf 141304224768237)) (leaf 470490374939)) (.fork (leaf 57826173) (leaf 103915460059181))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,(carry (bothC h 37 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(incC true 26 52 7 (by decide +kernel))⟩,⟨(monoC true 28 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 130306155323469)) (leaf 47380054034)) (.fork (.fork (leaf 53942691) (leaf 1049843277505555235159850156072)) (leaf 56628540203047))) (.fork (.fork (.fork (leaf 4440493) (leaf 140204577906811)) (leaf 461765157637)) (.fork (leaf 57056031) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 137997098901563)) (leaf 443509318355)) (.fork (.fork (leaf 55777923) (leaf 1198399711211152762293703704676)) (leaf 69823350956079))) (.fork (.fork (.fork (leaf 4522389) (leaf 767577834835439091427274178582)) (leaf 476933612333)) (.fork (leaf 58384727) (leaf 114912724033613))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(monoC true 17 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 30 61 11 (by decide +kernel))⟩,⟨(endC h 42 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 114912724066449)) (leaf 58384737)) (.fork (.fork (leaf 4522395) (leaf 792339658304644127970357018656)) (leaf 478275953455))) (.fork (.fork (.fork (leaf 4342045) (leaf 137997098901595)) (leaf 443643552467)) (.fork (.fork (leaf 55794309) (leaf 1208304440598833875863278780520)) (leaf 69825364353055)))) (.fork (.fork (.fork (.fork (leaf 7129) (leaf 130307497500845)) (leaf 48051224604)) (.fork (.fork (leaf 53959077) (leaf 1049843277800703140339202981928)) (leaf 56630687948871))) (.fork (.fork (.fork (leaf 4440501) (leaf 140204578398331)) (leaf 462973264647)) (.fork (leaf 57072417) (leaf 96217938911367))))) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 123709890928845)) (leaf 42686259806)) (.fork (.fork (leaf 4972718) (leaf 935920755438411884356153589818)) (leaf 35738356211759))) (.fork (.fork (.fork (leaf 4407763) (leaf 138004616012003)) (leaf 455590388467)) (.fork (leaf 56351433) (leaf 85218258296859)))) (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 134705544077493)) (leaf 53286355050)) (.fork (.fork (leaf 54893079) (leaf 1124119076801887445821395845190)) (leaf 67626072694811))) (.fork (.fork (.fork (leaf 4473317) (leaf 141304224768245)) (leaf 470624609051)) (.fork (leaf 57842559) (leaf 103915996946493)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 120409073868827)) (leaf 39192829977)) (.fork (.fork (leaf 4538785) (leaf 841863304062557166928214392852)) (leaf 33538661785629))) (.fork (.fork (.fork (leaf 4407711) (leaf 138003407790235)) (leaf 452503003883)) (.fork (.fork (leaf 56122029) (leaf 1267728283084202655529647472768)) (leaf 69826975162455)))) (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 132506789159081)) (leaf 51004375112)) (.fork (.fork (leaf 54532587) (leaf 1074605100974805312646807699506)) (leaf 62129856897071))) (.fork (.fork (.fork (leaf 4456895) (leaf 141303419363537)) (leaf 466060649233)) (.fork (leaf 57449295) (leaf 99517815234611))))) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 127008827564131)) (leaf 44025258081)) (.fork (.fork (leaf 53002939) (leaf 990414902064898750246649135120)) (leaf 51132995575837))) (.fork (.fork (.fork (leaf 4424137) (leaf 139100905971885)) (leaf 458677773053)) (.fork (leaf 56711925) (leaf 91819355463811)))) (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 136904298930377)) (leaf 437468783299)) (.fork (.fork (leaf 55253571) (leaf 1143928535577249675705230409806)) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4489713) (leaf 698225385127853240133640929290)) (leaf 473846227747)) (.fork (leaf 58383297) (leaf 109412615250051))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 118211393151111)) (leaf 58399683)) (.fork (.fork (leaf 4522497) (leaf 822024830477183337389646970892)) (leaf 13745036271621))) (.fork (.fork (.fork (leaf 4358525) (leaf 138001260044443)) (leaf 448207512287)) (.fork (.fork (leaf 55958169) (leaf 1242968575345848894931856703606)) (leaf 69825498701911)))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 132505178579089)) (leaf 49796268086)) (.fork (.fork (leaf 54352341) (leaf 1064685864255900868649226977326)) (leaf 62126769446957))) (.fork (.fork (.fork (leaf 4440549) (leaf 140204713140347)) (leaf 464449839883)) (.fork (leaf 57252663) (leaf 97318524526761))))) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 124802288115811)) (leaf 43219853397)) (.fork (.fork (leaf 5021876) (leaf 980510172086854270676569718796)) (leaf 47832447000599))) (.fork (.fork (.fork (leaf 4407803) (leaf 138005018599603)) (leaf 457066963705)) (.fork (leaf 56515293) (leaf 87421576536091)))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 136901614280873)) (leaf 54494462076)) (.fork (.fork (leaf 55073325) (leaf 1129071441495734758279360872520)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 4489627) (leaf 141304358985951)) (leaf 472235418401)) (.fork (leaf 58039191) (leaf 105015642808479)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 123709085556881)) (leaf 41743278143)) (.fork (.fork (leaf 4555259) (leaf 871577492225609516479488327712)) (leaf 35737953542169))) (.fork (.fork (.fork (leaf 4407735) (leaf 138004481400955)) (leaf 454113813233)) (.fork (.fork (leaf 56187573) (leaf 2431034422976244434814670925645829369170640906)) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 133606032564323)) (leaf 51944013910)) (.fork (.fork (leaf 54712833) (leaf 1084509830362490931464203714614)) (leaf 67623924949019))) (.fork (.fork (.fork (leaf 4456961) (leaf 141304224686305)) (leaf 467537224469)) (.fork (leaf 57645927) (leaf 101717107974313))))) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 130303738617901)) (leaf 45501833335)) (.fork (.fork (leaf 53746059) (leaf 1030033819615609697566438064160)) (leaf 53332555702301))) (.fork (.fork (.fork (leaf 4440461) (leaf 139105067163771)) (leaf 460288582399)) (.fork (leaf 56892171) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 4325687) (leaf 136905372803241)) (leaf 442032743119)) (.fork (.fork (leaf 55433817) (leaf 1158785629363652716749034913876)) (leaf 68727732019293))) (.fork (.fork (.fork (leaf 4506025) (leaf 747749031476021552104815771662)) (leaf 475457037097)) (.fork (leaf 58384705) (leaf 113809185431687)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 118208171532423)) (leaf 58384765)) (.fork (.fork (leaf 4522453) (leaf 792339658304644129070137147440)) (leaf 7147429601283))) (.fork (.fork (.fork (leaf 4358465) (leaf 137997233119323)) (leaf 447939044063)) (.fork (.fork (leaf 55827081) (leaf 1223161534459014884902752075886)) (leaf 69825364418639)))) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 132503030833321)) (leaf 48453926946)) (.fork (.fork (leaf 54319569) (leaf 1054795642494563965795006758954)) (leaf 61029808201775))) (.fork (.fork (.fork (leaf 4440525) (leaf 140204578791547)) (leaf 463241732871)) (.fork (leaf 57105189) (leaf 97318389293101))))) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 123710025162911)) (leaf 42951385169)) (.fork (.fork (leaf 5014111) (leaf 945862961526514563876414799934)) (leaf 40133852209157))) (.fork (.fork (.fork (leaf 4407791) (leaf 138005018271867)) (leaf 455858856691)) (.fork (leaf 56482521) (leaf 85218258542619)))) (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 135802505322647)) (leaf 53823291506)) (.fork (.fork (leaf 55040553) (leaf 1129071441495703231432567619656)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 4473337) (leaf 141304358969585)) (leaf 470893077275)) (.fork (leaf 58006419) (leaf 105014032031895)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 123709085196433)) (leaf 40669405231)) (.fork (.fork (leaf 4555177) (leaf 846815668756404478836625522710)) (leaf 35736342749209))) (.fork (.fork (.fork (leaf 4407727) (leaf 138003542139035)) (leaf 452771472107)) (.fork (.fork (leaf 56154801) (leaf 1267728283084220674326203465856)) (leaf 72019286728707)))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 132507057627309)) (leaf 51407077454)) (.fork (.fork (leaf 54680061) (leaf 1084492905179650891422031331382)) (leaf 65428391780451))) (.fork (.fork (.fork (leaf 4456945) (leaf 141303956250849)) (leaf 466329117457)) (.fork (leaf 57613155) (leaf 100615985488007))))) (.fork (.fork (.fork (.fork (.fork (leaf 655) (leaf 128108474425541)) (leaf 44964896879)) (.fork (.fork (leaf 53565813) (leaf 1015176725534081272640691126410)) (leaf 53330676293657))) (.fork (.fork (.fork (leaf 4424193) (leaf 139105066770555)) (leaf 460020114175)) (.fork (leaf 56859399) (leaf 95111044505643)))) (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 136904835899561)) (leaf 440556167885)) (.fork (.fork (leaf 55401045) (leaf 1153833264669805403740172337234)) (leaf 68727060930605))) (.fork (.fork (.fork (leaf 4497955) (leaf 737863646672391243276268879882)) (leaf 475188568873)) (.fork (leaf 58384685) (leaf 112711552868493))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 119311039013063)) (leaf 38521659407)) (.fork (.fork (leaf 4538769) (leaf 822053845287203943693542785036)) (leaf 29140078338053))) (.fork (.fork (.fork (leaf 4407687) (leaf 138001394393243)) (leaf 451026428647)) (.fork (.fork (leaf 55990941) (leaf 1252872095844639916863203786938)) (leaf 69826572574823)))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 132505178595473)) (leaf 50467438656)) (.fork (.fork (leaf 54499815) (leaf 1064700371882249584611597336622)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 4456873) (leaf 141302345474257)) (leaf 464718308107)) (.fork (leaf 57285435) (leaf 99513654517813))))) (.fork (.fork (.fork (.fork (.fork (leaf 643) (leaf 125908377215173)) (leaf 43756789853)) (.fork (.fork (leaf 5218508) (leaf 990414902064831194602836918288)) (leaf 48930482233353))) (.fork (.fork (.fork (leaf 4424105) (leaf 138005152948451)) (leaf 457335431929)) (.fork (leaf 56548065) (leaf 89619258433539)))) (.fork (.fork (.fork (.fork (leaf 4309293) (leaf 136903762043081)) (leaf 435857973953)) (.fork (.fork (leaf 55220799) (leaf 1138976170883411369896696709196)) (leaf 68725718556749))) (.fork (.fork (.fork (leaf 4489643) (leaf 141304358985975)) (leaf 473577759523)) (.fork (leaf 58203051) (leaf 109411004637315)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 585) (leaf 123709085573265)) (leaf 42548682827)) (.fork (.fork (leaf 4563499) (leaf 911196409186092210184163819568)) (leaf 35738356146207))) (.fork (.fork (.fork (leaf 4407751) (leaf 138004481728683)) (leaf 455321920243)) (.fork (leaf 56318661) (leaf 85216110813211)))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 134702322065461)) (leaf 52615184480)) (.fork (.fork (leaf 54860307) (leaf 1104319288916514748262704857150)) (leaf 67624193450011))) (.fork (.fork (.fork (leaf 4473257) (leaf 141304224751857)) (leaf 467805692693)) (.fork (leaf 57809787) (leaf 103915459813421))))) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 130303739125805)) (leaf 47245819920)) (.fork (.fork (leaf 53926305) (leaf 1049828770395719859609753681960)) (leaf 53332555767885))) (.fork (.fork (.fork (leaf 4440475) (leaf 140200551768223)) (leaf 461630923525)) (.fork (leaf 56924943) (leaf 96211495673899)))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 136905775308983)) (leaf 443375084243)) (.fork (.fork (leaf 55761537) (leaf 1193447346517305449837751713954)) (leaf 69823350956063))) (.fork (.fork (.fork (leaf 4506085) (leaf 767577832769376733023948816406)) (leaf 476799378221)) (.fork (leaf 58384725) (leaf 114912455614661))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 117111747322053)) (leaf 58384753)) (.fork (.fork (leaf 4522421) (leaf 792339658304644129070137147424)) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4342113) (leaf 137997233119291)) (leaf 443777786579)) (.fork (.fork (leaf 55810695) (leaf 1223161534422098876556561989742)) (leaf 69825364418591)))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 131404458745903)) (leaf 48185458718)) (.fork (.fork (leaf 54303183) (leaf 1049843277800734667185862017064)) (leaf 57731273482279))) (.fork (.fork (.fork (leaf 4440517) (leaf 140204578660475)) (leaf 463107498759)) (.fork (leaf 57088803) (leaf 96218610196615))))) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 123710025097375)) (leaf 42817151055)) (.fork (.fork (leaf 5014110) (leaf 940910596906454227163330347068)) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 4407779) (leaf 138004750229731)) (leaf 455724622579)) (.fork (leaf 56367819) (leaf 85218258313243)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 134706081079523)) (leaf 53689057392)) (.fork (.fork (leaf 55024167) (leaf 1129071441200555326253214793800)) (leaf 67626206978075))) (.fork (.fork (.fork (leaf 4473321) (leaf 141304358969569)) (leaf 470758843163)) (.fork (leaf 57990033) (leaf 103916265447477)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 123705863954577)) (leaf 39729766433)) (.fork (.fork (leaf 4538825) (leaf 846815667870933741150711365654)) (leaf 35736342732825))) (.fork (.fork (.fork (leaf 4407723) (leaf 138003407855771)) (leaf 452637237995)) (.fork (.fork (leaf 56138415) (leaf 1267728283084220669928156954752)) (leaf 72018749857795)))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 132506789388457)) (leaf 51272843340)) (.fork (.fork (leaf 54663675) (leaf 1079557465668652625655670014100)) (leaf 65427854876743))) (.fork (.fork (.fork (leaf 4456905) (leaf 141303956119769)) (leaf 466194883345)) (.fork (leaf 57465681) (leaf 99517816021045))))) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 128108474212521)) (leaf 44562194537)) (.fork (.fork (leaf 53188935) (leaf 1000319630567095617528907464724)) (leaf 53328528777241))) (.fork (.fork (.fork (leaf 4424165) (leaf 139105066262651)) (leaf 458812007165)) (.fork (leaf 56728311) (leaf 92918464454791)))) (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 136904835670185)) (leaf 440421933773)) (.fork (.fork (leaf 55384659) (leaf 1153833264669796396540917596242)) (leaf 68726792233005))) (.fork (.fork (.fork (leaf 4489729) (leaf 703197093815532109814848192524)) (leaf 473980461859)) (.fork (leaf 58384669) (leaf 110512261111943))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 119310502125765)) (leaf 38118957065)) (.fork (.fork (leaf 4530727) (leaf 822053845287203942044074016780)) (leaf 18143619768329))) (.fork (.fork (.fork (leaf 4366867) (leaf 138001260109979)) (leaf 450892194535)) (.fork (.fork (leaf 55974555) (leaf 1247918824308831417896466317432)) (leaf 69826438291503)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 132505178579145)) (leaf 50064736314)) (.fork (.fork (leaf 54483429) (leaf 1064700371365736244199323451438)) (leaf 62127843434573))) (.fork (.fork (.fork (leaf 4456849) (leaf 141302345441441)) (leaf 464584073995)) (.fork (leaf 57269049) (leaf 99509896388659))))) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 125907840344261)) (leaf 43488321625)) (.fork (.fork (leaf 5218380) (leaf 990405230067978467210733617168)) (leaf 48929945346057))) (.fork (.fork (.fork (leaf 4424081) (leaf 138005018599635)) (leaf 457201197817)) (.fork (leaf 56531679) (leaf 88521357615255)))) (.fork (.fork (.fork (.fork (leaf 4309291) (leaf 136903762026697)) (leaf 54628696190)) (.fork (.fork (leaf 55204413) (leaf 1138976170883397857448144502860)) (leaf 68725718556701))) (.fork (.fork (.fork (leaf 4489633) (leaf 141304358985967)) (leaf 472369652513)) (.fork (leaf 58186665) (leaf 107211444477955)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 123709085556937)) (leaf 42280214599)) (.fork (.fork (leaf 4555265) (leaf 871577492225609516479488393248)) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4407743) (leaf 138004481663099)) (leaf 454248047345)) (.fork (leaf 56302275) (leaf 85214231765019)))) (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 133606435217507)) (leaf 52212482138)) (.fork (.fork (leaf 54843921) (leaf 1104319288916514748262704726078)) (leaf 67624059232283))) (.fork (.fork (.fork (leaf 4465183) (leaf 141304224751841)) (leaf 467671458581)) (.fork (leaf 57662313) (leaf 102815008776219))))) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 130303738880045)) (leaf 46843117578)) (.fork (.fork (leaf 53762445) (leaf 1030033819615609698666218192928)) (leaf 53332555767837))) (.fork (.fork (.fork (leaf 4440469) (leaf 139105067229307)) (leaf 461496689413)) (.fork (leaf 56908557) (leaf 96211495673871)))) (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 136905641205941)) (leaf 442166977231)) (.fork (.fork (leaf 55450203) (leaf 1188490447982663666200514658400)) (leaf 69823216607263))) (.fork (.fork (.fork (leaf 4506027) (leaf 747768376060022817247728025614)) (leaf 476665144109)) (.fork (leaf 58384717) (leaf 113812943986823)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 118210990497927)) (leaf 58384767)) (.fork (.fork (leaf 4522489) (leaf 817101480593356630685620125706)) (leaf 11545476112387))) (.fork (.fork (.fork (leaf 4358523) (leaf 137997233135739)) (leaf 448073278175)) (.fork (.fork (leaf 55941783) (leaf 1228109365533442170262822191216)) (leaf 69825498701855)))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 132505178546321)) (leaf 49259331630)) (.fork (.fork (leaf 54335955) (leaf 1059748007188411278803332268172)) (leaf 62125695688749))) (.fork (.fork (.fork (leaf 4440533) (leaf 140204578857083)) (leaf 464315605771)) (.fork (leaf 57236277) (leaf 97318390276241))))) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 124801751244899)) (leaf 43085619283)) (.fork (.fork (leaf 5021748) (leaf 965653078595662189055595044870)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 4407799) (leaf 138005018534011)) (leaf 456932729593)) (.fork (leaf 56498907) (leaf 87420906365063)))) (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 135802505322675)) (leaf 54225993848)) (.fork (.fork (leaf 55056939) (leaf 1129071441495734758279226654792)) (leaf 68723570810925))) (.fork (.fork (.fork (leaf 4489617) (leaf 141304358985919)) (leaf 472101184289)) (.fork (leaf 58022805) (leaf 105014166282395)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 123709085524113)) (leaf 41206341687)) (.fork (.fork (leaf 4555249) (leaf 871577492225609515379708264480)) (leaf 35737416622125))) (.fork (.fork (.fork (leaf 4407731) (leaf 138003676356763)) (leaf 453979579121)) (.fork (.fork (leaf 56171187) (leaf 1267728283084220674327277207680)) (leaf 72020360470531)))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 132507057823917)) (leaf 51809779796)) (.fork (.fork (leaf 54696447) (leaf 1084509830362490931463398277174)) (leaf 67623924883483))) (.fork (.fork (.fork (leaf 4456953) (leaf 141303956250857)) (leaf 467402990357)) (.fork (leaf 57629541) (leaf 100616656707719))))) (.fork (.fork (.fork (.fork (.fork (leaf 657) (leaf 129207986053219)) (leaf 45099130993)) (.fork (.fork (leaf 53582199) (leaf 1025081454921766890906921844766)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 4432411) (leaf 139105067032699)) (leaf 460154348287)) (.fork (leaf 56875785) (leaf 95119231787051)))) (.fork (.fork (.fork (.fork (leaf 4325661) (leaf 136904835899593)) (leaf 441898509007)) (.fork (.fork (leaf 55417431) (leaf 1158785629363652716749034520660)) (leaf 68727329169461))) (.fork (.fork (.fork (leaf 4506001) (leaf 742796666782183246296282071052)) (leaf 475322802985)) (.fork (leaf 58384695) (leaf 112713163448397))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 120407194820635)) (leaf 39058595863)) (.fork (.fork (leaf 4538779) (leaf 841863303177095435342177665044)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 4407707) (leaf 138001528610971)) (leaf 452368769771)) (.fork (.fork (leaf 56007327) (leaf 1267728283010415679234809266304)) (leaf 69826975162423)))) (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 132506252353681)) (leaf 50601672770)) (.fork (.fork (leaf 54516201) (leaf 1064700371882249584611865968782)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4456879) (leaf 141303419314385)) (leaf 464852542219)) (.fork (leaf 57432909) (leaf 99517413531813))))) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 125908377247941)) (leaf 43891023967)) (.fork (.fork (leaf 5218911) (leaf 990414902064898750246514917392)) (leaf 48934106603545))) (.fork (.fork (.fork (leaf 4424109) (leaf 138005287166179)) (leaf 458543538941)) (.fork (leaf 56695539) (leaf 91818818592899)))) (.fork (.fork (.fork (.fork (leaf 4309295) (leaf 136903762043093)) (leaf 437334549187)) (.fork (.fork (leaf 55237185) (leaf 1143923699357457876775989264462)) (leaf 68725987057693))) (.fork (.fork (.fork (leaf 4489697) (leaf 693292364427837485998026178580)) (leaf 473711993635)) (.fork (leaf 58219437) (leaf 109411541508227)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 123709622493385)) (leaf 42682916941)) (.fork (.fork (leaf 4972590) (leaf 911196409186092210184164016176)) (leaf 35738356211743))) (.fork (.fork (.fork (leaf 4407759) (leaf 138004481728715)) (leaf 455456154355)) (.fork (leaf 56335047) (leaf 85216110829595)))) (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 134702591025205)) (leaf 52883652708)) (.fork (.fork (leaf 54876693) (leaf 1119161876109595754168954421316)) (leaf 67626072629275))) (.fork (.fork (.fork (leaf 4473315) (leaf 141304224768237)) (leaf 470490374939)) (.fork (leaf 57826173) (leaf 103915460059181))))) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 130306155323469)) (leaf 47380054034)) (.fork (.fork (leaf 53942691) (leaf 1049843277505555235159850156072)) (leaf 56628540203047))) (.fork (.fork (.fork (leaf 4440493) (leaf 140204577906811)) (leaf 461765157637)) (.fork (leaf 57056031) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 137997098901563)) (leaf 443509318355)) (.fork (.fork (leaf 55777923) (leaf 1198399711211152762293703704676)) (leaf 69823350956079))) (.fork (.fork (.fork (leaf 4522389) (leaf 767577834835439091427274178582)) (leaf 476933612333)) (.fork (leaf 58384727) (leaf 114912724033613))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h ori sub fit),(bLLLLR h ori sub fit)⟩,⟨(bLLLRL h ori sub fit),(bLLLRR h ori sub fit)⟩⟩,⟨⟨(bLLRLL h ori sub fit),(bLLRLR h ori sub fit)⟩,⟨(bLLRRL h ori sub fit),(bLLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bLRLLL h ori sub fit),(bLRLLR h ori sub fit)⟩,⟨(bLRLRL h ori sub fit),(bLRLRR h ori sub fit)⟩⟩,⟨⟨(bLRRLL h ori sub fit),(bLRRLR h ori sub fit)⟩,⟨(bLRRRL h ori sub fit),(bLRRRR h ori sub fit)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h ori sub fit),(bRLLLR h ori sub fit)⟩,⟨(bRLLRL h ori sub fit),(bRLLRR h ori sub fit)⟩⟩,⟨⟨(bRLRLL h ori sub fit),(bRLRLR h ori sub fit)⟩,⟨(bRLRRL h ori sub fit),(bRLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bRRLLL h ori sub fit),(bRRLLR h ori sub fit)⟩,⟨(bRRLRL h ori sub fit),(bRRLRR h ori sub fit)⟩⟩,⟨⟨(bRRRLL h ori sub fit),(bRRRLR h ori sub fit)⟩,⟨(bRRRRL h ori sub fit),(bRRRRR h ori sub fit)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr_0 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 5 0xbfc0f385a104c2168c0dc81c103920b840eb84c3094e103c208826504960bc417781d905ee0b8c13381cb08d2070c16d81bb04be06cc23a847b088206b40d18199031e167c13f8145029a0a1c0af8167052605e415182ad04a210ac2bf80c901b6033406980d90a86150422283f10b26134c2b2459f8002002c001800f07260e541cc823b047e04c4099826f026a04e409f827704e6090c1cd82408b4700040058003001e0e4c1ca839707320eb41f5823b047e0914123824f026204cc1378135027206c40d581a1032e06340c182a302f205c40b481610512053c0a382810b46167c207841104960a4c0b3815f050e05340a2827f027e09dc1398243073609022cfc0010016000c0078393072a0e5c1cc83ad07d608ec11f8245048e093c098813304de04d409c859f04e609041cd83a10b3a096c1ed82cb048606a413b819f04fe06540a2818b029a060414382a102be05dc0b781668b3f00040058003001e0e5c1d683eb048a091c127813f04f209fc0a2814d050e057c0b3816f052605dc12582a107b60604121818b0746065412d819f059606a22d1c0010016000c0078393072a0e5c1cc83ad07d608ec11f8245048e093c098813304de04d41d2839d073e0904139813f04f209fc1218145081e053412d82870596057c0d48167033e05bc0ca81770316060415045a18002002c0048015000e004c1c98395072e10a41cc83ad07d608ec11f8245048e093c1348131026609bc09a804104120bfc0f3859b039a131424d849908b610dc132825f05e20b740dd85a1035606840cb818d03060a8c0bc85a30b3a0904139813f04fe05140a6828702be059c0b7829302ee092c150859f030206a40c5819f0329168e000800b001200540028393072a0e5c182830707320eb408f8123044208ec11f8245048e09a4098813304de04d409c813d04fa050c0a5828502ba059402081270256082417f81b905a60b6c0e581d103ae0ba417781e505ee0bf413381f1060607cc0fc826b0906092c14882930532059c126815f06320c6c143814d028a09fc09f827304820c4c279850106720d2412e84d504c51686004801504d201040d882cd0372096c16d8485039609ac0e8830303ae0bf40f282ee8b3f002400a8003001e09a402083a50906096c13582cb060606e417e82db03ca072c17781d703a11676000800b0006003c1c98395072e0e641d683eb047608fc1228247049e04c4099826f026a04e409e827d0286052c142815d02ca0e741d0824b04b60a44165817703520a840cf8181032a062a2cdc0070026109c21482690082082417f81e703c2076c0e982e503b20984178845b04c9) (ReplayFast.packedGroup 4 0xfac00b801d023e048c110800d049e09a4020820b042204a40968209079e0bfc0f385a104c2168c0dc81c103920b840eb859b037605bc0bb82a10b4e092c24684c1094a122c13282f105de07640f282f705c60bf413381cb060611a416d826b04be1214220847508f6096c16681ab0342065c0c682ab04a210ac2bf80c901fa036c08580cd01a6036407f81030b4a15042a9844507e214cc2c9841f0ac9169e000800b00120054001800f000e004c0088393072a0e5c1848325084e10a41cc83ad07d6005c08f8123044208ec11f8245048e093c1348131026609bc09a8041041604b410482ff0b4209842d181b90382072417081d703ba166c0dd81b3035a068c0cc818f030a0a940bd8293052a05e40b482a302c2060c1568289031a09440a78197028e068414081ab02820b3412d848507420e8c120827304ea09e409b824304e209b411e83f5078e10041d3852d01ce03d406e85a504ce0bd417b82fd05de0c0c13284c704d516960088017023e048c1058129079e11a423985428b37001c0098427085209a4020820905fe079c2cd81cd0b4209840e182dd0396097c171845903b20bc4132459d8002002c00480150006003c003801300220e5c192842708520eb41f58017023e048c1108245048e093c1348041041604a40968209079e)) (q (ReplayFast.packedGroup 3 0x684178819705d206341318183069e0a8c27b8299069209322cfc0010016000c007801107260e541cb8309064a0e641d683eb002e047c0918221047608fc1228247049e09a4098813304de04d409c813d04fa050c0a5828502ba0594020820b025a082417f859b037616a417b8267027e167c09d827307b604dc1208271073a0e84136824b04b608f414882cd07ea0f1c1d3817703560a840d08197031a0aac12884010b4a14b406e80f501cd16a60038013084e10a42d082610b4606e40e081c905c2075c0ef82ef03b20994171845903960b6c12f45a78002002c0048015001e001c0098011060e0c9421384290732) (q (ReplayFast.packedGroup 2 0x2400a8003001e001c0098005072e0c142138429075a0fac08f812304420914123824f04d20104093812b04120c3417f81e70b4209842d181b903820724170859b037616a40f282f705fa099c0f8830303ea167c13f8145029a0a1c0af816702de169c1d2835b09060d5c12d826b059a131c27281ab04ca) (ReplayFast.packedGroup 0 0x2400a8269008216a40f282fd06061684261859d090609aa2d0c0010016))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_0 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_0).2 = 0x21000000000000001000042001000048111000090000000040000410002000220 := by rfl
theorem last_0 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x21000000000000001000042001000048111000090000000040000410002000220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_0 ok_0
set_option maxRecDepth 65536 in
private def pr_1 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 5 0x974271826a8b5f002400a8007002610a41348041098a116c135826506060bbc17e81e48b5b001c009842703a20b840e5826105b610dc12f45ab801200540038013084e09a40f8830105fa09ac0f284c505de09840eb82e08b5300040058009002a000c0078007002600141c98395084e10a41cc8121024608ec11e823f04d204c41368271026e049c2d1824d062e0c6418d85a7094e126c207826504c2090c170827b03ae09d4177824103ca0c4c17e850103f207c22d3c0010016002400a8003001e001c009800507260e541cb842708520e641d683eb0242048c11d823d047e09141278269026209b41388137024e166c0dd85a3049a0c5c18c831b073e0e8c1cd83150482140413a81f9028207c414082fd028e07940a7815702be059c0b78177054206040c58195033e06a42d2824b052605e41518183031a065c0d081ab03620b340dc825b0382129c24d81c904ca098417082ef03ad169600480150006003c0038013084e10a4252849908220994130825b05de0b2c0eb81b905c207240e045a38002002c001800f07260e541cb8399075a0fac11d823d047e0914127813104da09c409b859b037606cc0d681a30332063c0c282a5053605c40b4816102b205440a482830b460e7c1d1839b048209d40a08281028e053c0ab815f02ce05bc149829904960a8c208818304b606341668197035606822d1c0010016000c0078393072a0e5c1cc83ad07d608ec11e823f048a093c098826d04e204dc2cd81bb0b460e941ce824104ea050413d82810486051c207814f04b6055c166815f0356059c0d0816f032e0a640c681830545168e000800b0006003c1c98395072e0e641d683eb047608f411f8245049e04c41368271026e04ec09f827f028a05340aa815d02ca166c0dd85a302ce057c0ab814f028e0a040a0827904ea090c12083db081e0e84125825b05220b3414c81ab054606840c181970319168e000800b0006003c1c9839507320fac11d823d047e093c098826d04e204dc2cd81bb02de0a4c2ce8299049609d415184110482060c1d0818d04b6065c16681ab0341166e0038013084e10a4134804104120bfc0f381e103b6166c0ec82f104ca116422d825f04c20b7417281cc8b4300140908123024e0c6418d85008b37074c0e6859a8b3f002400a8003001e001c0098427085209a4020820905fe079c0f081db0982129424c841104ca098417882e505c207640e681d70b360bbc0dd81e5059a0bf412d8303090a09aa2cec0010016000c0078397075a09140b8829302d2092c0b083db02b2090c0a8827b02920a0a2cdc0070026109c0e182dd0396097c171843704c1) (q (ReplayFast.packedGroup 4 0x4dc2d382ef03ae16b40dc82cb0b5e0a040a3814f02ae057c0b382930b3a092c13a85a5074209022d7c0010016000c0078393072a0e6411d823d047e04c41368271026e04ec2d3814104f209d41218241081e0e8412d45ad838216b40e445a98002002c001800f07260e541cb8399075a08ec11e823f048a04c41368271026e04ec09f827f028a05340aa815d02ca169c0b7829102ce092c0af83db02ae090c0a78279028e0a022cfc0010016002400a8003001e001c009800507260e541cb842707320eb41f58121024608ec11e823f048a093c134813104da09c409b813b027e09fc0a2814d02aa05740b281270b46093418b83190636129c252845908b6092c12f826105220a4c0bb81670542057c0c081570316053c0ca8147033e0a040d4814104ea09041d0831304b6140416581f9037207c416d82fd0396079417181df03b1166e000800b001200540038013072e109c21483ad07d6091412782690082166c0dd81b3035a068c0cc818f030a0a940bd81b1059a06e416981c10392167c125829502d205840ac815102920a0c2d4825b090a16b40eb81dd03c60bec2d782610b560994263845904d6097c18182db05fa072c0f282e303be07622d5c00504d2010410482ff0b46093418b85ab05de07e40f282f70b420bf413383350606) (ReplayFast.packedGroup 3 0xc6418d85a7074a0d74241839d0a0a09040fc827503e2050417e828103ca051c0a7815702be059c0b78177054206040c58195033e06a40d781b7037e071c17781d70b5a06e4165825b0986126c135826106020b7c17d81d503c60bb22d3c0010016001c009800507260e541cb842907320eb41f5823b047a08fc122824f04d204c41368271026e168c12683170b4e166c0d581a1032e06340c182a302f2167c13285a902ee0a840c0818b032a067c0d485af03ca0bf40f881f90b420c4c1208275028216741408167028e057c0ab814e8b5f00040058003001e0e4c1ca839707320eb411d823d047e0914098826d04e2))) (q (ReplayFast.packedGroup 2 0xbf414081e5028e077c0a781d902ae057c0b3816f02ee0a840c0818b032a067c0d485ad04ca129c22c845b04b6097c13082cb05c606e40e582da8b5b00040058009002a000c0078007002600141c98395072e109c1cc83ad07d60484091823b047a08fc122824f04d204c41368271026e049c2d1824d062e) (q (ReplayFast.packedGroup 1 0x10a41cc83ad07d60484091823b047a08fc122824f04d204c41368271026e049c2d1824d062e0c6418d85a7074a0d741ce8505048207e413a81f10282) (ReplayFast.packedGroup 0 0x2002c00480150006003c0038013000a0e4c1ca8397084e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_1 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_1).2 = 0x21000000000000001000040001001048111000090000000040000800002010020 := by rfl
theorem last_1 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x21000000000000001000040001001048111000090000000040000800002010020 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_1 ok_1
set_option maxRecDepth 65536 in
private def pr_2 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x611)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_2 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_2).2 = 0x2020220 := by rfl
theorem last_2 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2020220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_2 ok_2
set_option maxRecDepth 65536 in
private def pr_3 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x2c001800f07260e541cb8399075a0fac11d823f048a093c098813304de04d409c813d04fa050c0a5815302b6058c0d781a9033e06540c582a90b720a7c2078175051e092c1ce839f0482090c13c82728b7700441d983c70242048c1108129025a0f3c1fa840108e614b42a180e701ea03722dcc0010016000c0078393072a0e5c1cc83ad07d608ec11f8245049e04c4099826f026a04e409e827d0286052c0a9815b02c605ac0b9829d054e0aa40c4829f032605d40ce828f034e092c16483a504b516ce000800b001200540038013002210c41d683eb07660f1c0908123044204b41fa85b30b2e163c26384c5083215f429680a3016e02aa2d9c00100160054009800500220eb41d983c70242048c1108127025204ac09683cf07ea02d406c80f3021202dc06d80f50216024c05f80dd01c603dc296843f080216cc2a183e30a8e12741db85448b67001c0098431007208cc2c045ad8002002c0048015001e0e64090812302520e9c1d785ad098a126c24c85a70a6a11a40478597016e02d22d6c0010016002400a8007002610c41d683eb0242048c09485b708d216b426084a50b2e15f405a80b7014516b6000800b001200540078007002610c41cc83ad07d616b42be80a301be02dc07a80b501d2165c26185348b5b00040058009002a003c1cc84c7094e165c29a80b5016e023a2d5c0010016002400a800f000e004c2138429073204840918269008204a410482ff03ae07740f182fb0b5609842d683a7075e16cc2db846904ce0bdc1778265098e129c25285970a6a02d405b808e8b6f00040058009002a001c009801108620eb41f583b3078e04840918129079e14f405680b7014615f425384a50b4d16ce000800b000e004c008842908620eb41f58121024608841348041025a082417f84550b6209942be82ef01460bdc05b8267015a16d22d8c0010016002400a800f000a00441cc83ad078e04840918221024e04a409683cf07ea129c25285a70a6a0f8c0478101016e042c05780fb0a8e0edc2a245ad8002002c0048015000e004c002801107260e541cb842907320eb41f583b3078e04840918221047608fc122824f04d204c4099826f026a04e409e827d0286052c0a9815b02c60104093812d04120fd417f85ad04ca12b425784c7094e12942d8852d01ce03dc07a810b01ba039408485b30b6a099c17a82f705fa077c0f8830303b207e413582e3090a120c0e5825b04960b6c14781b9059606a40cf8195031606041508297049a0dfc18b8319063614122dac01107660f1c090812302520f3c23484d70a8516ce000800b001200541c98395072e0c941cc83ad07d60484091823b047e09141278269026204cc1378135027204f413e81430296054c0ad81630252164c2cb84d308d2162c23982510b66098c1a885a9040607c418082fd04d60794242848303be096c12581d9051e0b8c0ba81cb053e0b6c15481b903160b2c0ca81a9033d16ce000800b001200541c98395072e0e641d683eb047608fc122824f04d204c4099826f026a04e409e827d0286052c0a9815b02c6010410482ff03ce078417482eb03be0b8c0f281cb05fa0b6c18181b904d61214241825b04960b2c14781a902ea067c14f819503160aa22d8c0010016002400a8003001e00441c98395072e0c941cc83ad07d60ecc1e3801f024200ac0918221047608fc122824f04d204c4099826f026a04e409e827d0286052c0a9815b02c605ac0b9829d008204b410483f505fe079c0f0822508321124200859304a202d408482a7016e042c0c4808f01ee064c29a852b033a0ea410981a70b3e16bc13182e905d6077c17181e503960bf416d8303037209ac242848304b6092c165828f035205d40cf829f032a062c15445af800a0484091822102560d441a3834f0a39167e000800b00120054001800507260e5418283070242048c1108269024e04ac02b80610406016403181f10602010c02d82fd04d60794242848303be096c27881d905920c442cf84f303960ce416d82d104b916b6000800b001200540038013002210c41d683eb07660f1c0908123044209a40208129025a08241e783f505fe079c17882ef05d2079417b82fd04ce07c41818469040616b405b80a30afa131c135838b0b52150c06e80f501ce03cc29684190892164a2d6c01107660f1c0908123044204a409683cf07ea02ac056852d0a8611242d4835104c516ae0048015000e004c008842907660f1c0908123044209a40208129025a08241e783f505fe079c262849b0932116c13282f105de0ba40f282f705fa099c0f8830308d2080c135838b0b4e16a42a180dd01ea039c079852d083211242c945a9800a048401c8123044204ac23c823304c60d1c1a7851e8b4f0004005800f00220e641d983c70242048c09483cf074e0ebc29a853d011e02dc05645a5800e004c213842904d2010410482ff03ce07840ed81d305ca076413082f108b609922d1c01107660f1c09081230442049c094812d079e10ac219857f08be150a2d0c0070026109c22c845b04be098416c82e10391167e0038013084e10a40e882e303ae0984177845b04c916760038013084e070c16e81cb04be0b8c21b82608b3700040058015001e00441cc83c70242048c1108129025a0f3c1fa80ab019602dc06d808f017e14d424684890a8d) (ReplayFast.packedGroup 6 0xd2c0c682b904a916e6000800b07d604840918221049e049c0958197056e063412a82ab06960a842d7829700e6093403e831900f614022dec0010016001c0098397084e10a41d683eb048a093c134804104120bfc0f385ab086e1164130826505e20ba417081c9038206e40d881ab0342065c0c682ab054205dc2da816f05fa059c0f2815f05de055c173814f05be051c0e38281037e06dc2de45a18002001c00283050242048c110812702560c341a88347069e13dc029805d00b2018c022806109f60d0c28f45b58002002c0048015000a0e4c1ca839707320eb40908123047608fc1228131026609bc09a8139027a09f40a1814b02a6056c0b18041024e07c418181f904d6120c125828f052e093418b83190a01168e000800b000e004c0028011075a16ac21b83b70a8916b6000800b001200540078007002600140088399075a0ecc1e38121024608840938129025a0f3c1fa85ab086e11042d680b7015a02bc05a853d0b2e0f8c26185470a6a0edc0808545021603ea2d6c0010016002400a800f000e004c002801107320eb41d983c70242048c1108127025204b41e783f50b5610dc220808f012614d4261859701b203cc06d80f5017e037429e83e30a8e0edc2a245b38002002c0048015001e001c009801108620e641d983c7024200ec01e8123044204a409683cf0b5610dc22082370892114c29f80ad01ba02dc07a808f014a03c429a8587098608d42c145b780160054007800700260044213842908620ecc1e38121005200ec091822104d20104094812d04120f3c1fa82ff0b5610dc22c826104ca16dc13382f705de075c17081c9038206e40d881ab0342065c0c685b30892114c2d6852d09d608d405580e7016e03d404f80a5015203742c1858d0a7e088c24b849107e215ba2d9c0010016001c009800500220e5c192842708520eb41f583b3078e0484015803902460884122824f04d2049c094812b025a0f3c1fa85ab086e1164220826104ca16cc07a80dd01c2168c12882ab054205dc0b7816702be055c0a78147050216f40db81bf038e0b7c0ea82e705da098c17a8351068e0d3c17e81f1040616bc28f8225046614b42a180ab01960f8c05b80db012602fc2a383b70a8916de00883b3078e04840918221025204ac09683cf07ea16ac220846908ea11ec2a180cd01ba036c07a80c901ce15fc1ff852c8b6700441d983c70242048c110812d07ea039c079852d0832163a2d6c01107660f1c090803d0246088409683f50b56110411b844908a614b42c3810d023a045a2d5c0010016002400a8007002600441c98395072e0c942148399075a0fac1d983c7024200f40918221047608fc122824f04d204c4099826f026a04e409e827d0286052c0a9815b02c6010409683f504be16ac0e881cb05b606e40d881ab0342065c0c685ad046e112422a85b30b6e14b405580cb01ce043405b80db01ea047404980a3017e037408b85b504ce168425184c50936116c2c3826508a2094415582a102ee05bc0b3815f02ae053c0a382810b7a06dc16c81c9039e075417682f505fa0c0c13584850906096c12582cb051e06a40ba819f053e06540c582a88b4300040058009002a001c009800500220c9421883ad07d60ecc1e38121024608840938129025a0f3c1fa857d094e16840db81af0352067c0ca818b0b720944228854307c6151c1db85448b6f00040058007002600140088431075a0fac1e38121024608840938129025a0f3c1fa83a7075e16dc1f185bf0b6215f405180df016e03d405780ed0a8e0edc2a245bf8002002c0048015001e004c0088399078e04840918221025204b41e783f50936127429a8547011e02dc05745b7801200542db849b0b4d16ce000800b0012005400780070026004421883ad07d60f1c0908123044204a409683cf07ea12342528499091215f42a380a3016e02ba2d6c0010016002400a8007002610c41d683eb0b5a16cc26084a5093216fc2be80b7014516ce000800b00120054001800f000e004c002801107260e541cb8325084e10a41cc83ad07d60ecc1e3801f024200ac0918221047608fc122824f04d204c4099826f026a04e409e827d0286052c0a9815b02c605ac0b9829d0082049c094812d079e0fd42d984690b76094415382ab03120a840c98177033a05bc0d3816702be055c0a78147050216f40db82d90b42072413281cf05c2075413082ed0942131424d849d03c60bec2df80b7011e024404d8535075216a42c980d90212036c08580bf01ee151c296852b07c20894109859f0b5e098c17382ef03ca0bf40f8830303f209ac241824b051e0a5c1268317063214022d4c001001600140088393072a0e5c1cc83ad07d60ecc1e38121006a048c110823b047e09141278131026609bc09a8139027a09f40a1814b02a6056c0b18127025204b41e783f50832104c29680cb01ce036c07a80bf01ba151c29e854307c20f5c1d885a904960a3c1488175052e0a2c14f824d04920aa418b83190642062c282855d032a01540fc8537033e0164180822f084a0b0c026826b04b20e2c1c885248b53002400a8003001e09a402083a506ba120c12d855d04d60b2c29b8303060206a421182fd0406067c0f282b505de095417383450b5116fe00883b3078e04840918221025a0fd405580b50a5a10642c945bd8002)) (q (ReplayFast.packedGroup 3 0x1696000800b001200540018007002600140088393072a0e5c192842708520e641d683eb07660f1c00c801f0242048c110823b047e09141278269026204cc1378135027204f413e81430296054c0ad8163008204a4095812d04120f3c1fa82ff03ce16940e685ab086e1164220826104ca0bc40ec859d037606cc0d681a30b6e0e9c1fc820d075e16cc2d6846908ea11ec2d3853d098602b406680dd016e036c07a8093017e0324073857f08560ffc128852f0426168c2a383e10b7a098c1a385a106ae092c1478175053e0aa40c585b9034206ac0d881b90382072417081d705de079417e81f10b6a080c15085af0556) (ReplayFast.packedGroup 2 0x16002400a8003001e00441d983c70242048c1108129025a0f3c1fa85ab0882169424684c108220f6c244859b0a8e02fc06d80cd01b216742cb844908a614b41d7853e8b3b0054007801107660f1c0908123044204a409683cf07ea16ac22085a5091a12242a380bf01b6033423484750a85)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_3 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_3).2 = 0x21000000000000001000042001002048111000090000000040000810002010220 := by rfl
theorem last_3 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x21000000000000001000042001002048111000090000000040000810002010220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_3 ok_3
set_option maxRecDepth 65536 in
private def pr_4 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x611)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_4 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_4).2 = 0x2020220 := by rfl
theorem last_4 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2020220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_4 ok_4
set_option maxRecDepth 65536 in
private def pr_5 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x4dc138826d047a0fd41df84010a9a14b404a80b701551696000800b00220e4c1ca839706120e641d683eb07860f2400b811f024608ec11f8245049e04c41058129079e1694234853d015a033406e80b701b603d405180c901ce03cc2d3823d04da09c409b813b0b520a840bb816f0b42059c0a0815f0502055c0a781468b5300040058009002a000c0078007002600441cb8325084e10a421883ad07d6047c0918221048a093c1348041025204b410483cf05fe079c2ce82610302062c0ca859f094e103c132857d05e2110423a847b03b215fc171842b039609440e182ab037606340d98197035a06840d181ab033206c40c781b9055a070415181c902f20b840eb82ef03ca0bf4181826b0906092c149816702be055c0a781470502050413c827504860e6c12045a780220c241e48017023e048c110820b025a0fd41df852b0a5a105422485928b4b00040058009002a000c0078007002600441c98395072e0c24192842708520e641d683eb023e048c110823b047e09141278269026204cc137813502720104096820905fe1674130826705ee169412585a7027609cc09b824104e20e6c136823d07ea0efc2cd82510552062c0ca859f094e103c132824305de09dc0eb827f05c205140e4814d038205540dc815d036205940d58291034205dc0cb82a1031a0aaa2d3c0010016002400a8003001e001c0098005072e109c21483ad07d6047c0918245049e09a402081270b3a098409f827f028a05340aa815d02ca0a440bb82a10302062c0ca819f0b3e06a4253840f035e09940db82ef037e075c0e382e105be07240ea81c105da06e417a81b105fa06ac0f88303034207e41358197031a060c151817905320a4c126816706320c6c0af8157029e051c140827904860c541be85028b4b00040058009002a000c007800700260e4c1ca8397084e10a41cc83ad07d608ec11f8245049e09a4098813304de04d4020859d04c2120c1ce839f04d60904181827305fa0bd42d28281028e053c0ab815f02ce05bc0bb82a10302062c0ca819f0b3e06a425381af04ca06dc17681bf03aa0b7c0e345a58002002c001800f00220e4c1ca8309064a0e6408f8123044208ec11f8131025a050413c8275048604dc1e0840f04e2167c1368195047a062c1fa859b055209422d1c0010016000c0078393072a0e5c1cc83ad047608fc1228131026609bc09a8139027a09f40a1814b02a6056c0b1816d051e0594125815d073a0554120814d04e6051413f813e8b37004418483c30792005c08f81230442082c094812d079e100429680e701ee03d408580dd021214fc22885968b4300040058003001e0e5c1d68245027609d409f824104fe0e740a2824b029a0a440aa816502b9167e000800b002a003c00380130022109c214839907860f2400b811f024609a4020820b025208241e782ff0b3a09840cf81a90b3e06e40e081c905c2075c2d0825b0b36099417782f704ce11a429e80ad016e023c04a80a90a6a16341e084eb09ce15322cdc0010016002400a800f000e004c0088393072a0e5c184842707320eb41f583c30792005c08f8123044208ec11f8245049e09a40988041041604a40968209079e0bfc2cd81cd0b3a098425684af098e116412f82dd05b606ec16981cb059a0b8c0d582c303b2068415e81df032e079417b818d05fa099c0c181f1060611a4151820104d614f424180ad01ba03e412580b701ea042c04780e701e6041c29a83c10b460a440b2815d02aa05340a2827f027e04ec09b827104da08f41fa852d083211242c945a38002002c19283eb023e00c40918221049e04ac0bb829905420934155825108e6162c238822b08d611b412e825704b20cd419e83890a35168600480150006001c0098427085209a4020859d04c20d8c242835f0b420994263845904d6097c18182db05fa072c0f282e303be07622d0c001000e004c00283050646109c08f8123044209a4020812b04120bfc0f3859d04c20bc417781d905d2079417b82e305fa099c0e581f10606070c0fd826b05a61394271826304ba0d3c1a685088b3f00040058009002a000c0078007002600441c98395072e0c24192843107320eb41f583c30792005c08f8123044208ec11f8245049e04c4099826f026a082c094812d079e16740d882cb0356096c0d083a107460e940cb8241049606341398183027e0a8c13f8179028a0a4c0a6816702aa057c0ae815702ca053c148814702ee0a04150814104f20aac13a824304a204dc1e0827104da08f41fa84010a5a02ac07380f7016e03d408580a301ba042429f843308e611442be84c70b2d1676000800b00120054001800f000e004c0088393072a0e5c184832508520e641d683eb07860f2400b811f0246088411d823f048a093c13481310082082c0938129025a08241e782ff0942128c262849b0932116c21b849d04ca097c2ce80b7015a02bc05a853f0a7a11a41f182670b2e151c17b845107ea0bbc128823d03ae09b40e88271039604dc16d813b037204fc0d8827f035605140d0814d032e05540c6815d05560594150816d02ee05d4148829f04960aa41d2818b04b6065416581a9033d1676000800b001e00441cc83c30792023c04a85350782152a2cdc0070026109c21482690082082417f81e703c2076c0e982e503b20984178845b04c9) (q (ReplayFast.packedGroup 4 0x168c24784c10912167409d813704e209b411e83bf0a92025405b80ab016a169a2cec00100160e5c1d683eb048a093c2ce81a9033e06540c58181054205dc0b7816702be055c0a78147050204fc2cd827f053e05140ba814d02da05540b2815c8b3b002400a8003001e001c0098427085209a4020820905fe167413085a30982129420882650b4a099c17b82ef03ae0b840e481c1037206bc16581b704b606fc24281c704d60b7c18181d505fa0bd4176459b8002002c00480150006003c003801300220e4c1ca8309064a109c2148399023e048c110823b047e09a40988041025a082417f859d04c2168c26084a508220f6c13285a504ce0bdc17781d705c207240e081b9028209e412183a30736096c12082cb04ea06a409b819f04e20654136818b047a0aa41fa83bf0b3609422d2c0010016002400a800f000e004c0088431075a0fac1e183c9002e047c0918221041604a4095812d079e16742d1848d094a1224234853d015a033405b80db014602fc064857d088211d423d854707ee15fa2d1c0010016002400a801107260e541cb8309064a0e641d683eb07860f2400b811f0246088411d823f048a093c098820b025a168c0ba829f0b4a130c27584e70b3e06540c5818105520a84128817702de059c0af8157029e051c14081410b42) (ReplayFast.packedGroup 0 0x800b00120054007801107260e54184839907860f2411d823f0262)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_5 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_5).2 = 0x21000000000000001000082001000048111000090000000040000410002000220 := by rfl
theorem last_5 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x21000000000000001000082001000048111000090000000040000410002000220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_5 ok_5
set_option maxRecDepth 65536 in
private def pr_6 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0xe641d683eb07860f2400b8215024a08ec11f8243048a093c1348131026609bc09a813904ee09fc0a2814d02aa05740b2816d02ea0a7c0bf8189032606740d38041041604a410483cf05fe079c2cd839d0742096c16481b7037e071c2d484c7098a130413282610a6a092c178808f01d20a440ec80b701ea05dc17180ad01be0a840e5853f0afa070c21981bb04a20b3415581ab031a06840cb45a98002002c0048015001e001c009800500220e4c1ca8397060e0c94214843107320eb41f583c30792005c00e8215024a003411d823f048609141278269026204cc1378135027209dc13f8145029a05540ae816502da01041058211025208241e782ff03ce16a40e485ad062e0d1c1268297054206040c58195033e06a416581b90b4a075c2d780b7011e028c29a859f091a129424c848b0b460bdc132857d0356099c178847b034211a423a82e9032e14f4131818d019a115c15580db04a202ec06080c90aa615fc21685328b5f001c0098011084e10a41e183c9002e085409282690082082c0948209079e0bfc05680b50a7e14f423482670b2e0bdc22981df05de097c0ec826505b6116c0e582e304c116b6000800b001e001c0098011084e10a41cc83eb07860f2400b8215024a093c1348041041604a410483cf05fe16b41508181031606540cf81a9059606e42d281d70b5e14d404780b7015a02d429f853d08d2099c2cb82f708a6077c177825f03b2099416d845b03960b8c13045af8002002c0048015001e001c009800500220c1c192842708520e641e183c9002e007410a802b024a00341348041041608440948209079e0bfc0f3848d094a126424585a304ca09840d582f105de06840ec82e903ca0bdc0cb82e305fa099c0c681cb03e20c0c23482ab05b6080c135853d04a2097c1c580cd022a11dc23d80db023a02ec06080c90226154c299846b085a15fc2b3843908ae089428e82628b5b00040058009002a000c0078007002600141c98395072e109c2148399075a0854092823b047e090c1228269026204cc1378135027209dc13f8145029a05540ae816502da049c2cd839d062205dc14b8291049a092c18c84a50932169c132826105fa0b840f282ef03ad16a6000800b002a000c0078007002600140088393072a0e5c1828307064a109c2148399075a0fac1e183c9002e007410a802d005e00cc092800d047608fc1218245049e09a4098813304de04d409c827704fe05140a6815502ba05940b68175053e082c108812702520f3c2cd839d0622070416c81b904be0b2c21b845903520984132819f05be06540ea818b05da060415482a104a205dc14b84330522093429f824b062e0c6418980ad019a0454246848b0b4e140405b80db023a0bf402f80a101760304063811305ea018c133805b08d211ec2798553045a14cc2358229085a15942bc8407044e15d22cdc0010016002400a800f000e004c002801107260e541cb8305060e0c94213842907320eb41f583c30792005c00e8215024a003411d823f048609141278269026204cc1378135041608440938129061a0f3c120827304f20a040a3814f02ae057c0b3816f02ee0a840c0818b032a067c0d481af036e06fc0e3859b049a0c5c18c831b0b5216ac29a848d0982129424c848b0b46169c132826103560bf416f81a103ca07540cb859f05da06340e481e305ea0aac0e082d905f6099c12881b904be11a423b82cb08f614f412d80cd090a036c13580bb01820324180855303ea07e42998505085a0ef42bf843909ed16ae000800b00120054003801300220c94213842908620eb41f583c30792005c10a812504d20104105812904120f3c17f808f01d202dc07a80ad016a037c29f853d08d2099c17b85ab098e131413282610afa0bbc21981d704a20b8415581c9031a07040cb81b9034206c40d545ab864a09a42d3859705fa114c22882f504be09440ee82d90556075c0e4818d0b4a065c0dc81a1036206aa2d4c0010016002400a8003001e001c009842708520fac12782690986129c24d841104ca098416f81d505da078c17d85a705fa07942ce81c9038206e40d881ab0342065c0c68183054605e4149824b06ba120c282826b03f20c022d3c04103e20c0c0fc826b06fe14122cdc0010016002400a83eb049e09a402082990546060c0c68197034206ac0d881b9038207242d281d703ba166c261859d0b42079424182fd060609aa2cdc0010016002400a800f00220e4c1ca839907860f2400b8215024a082c09483cf0b4614d404780b7015a14f423482670b36121424185988b4b001c009842703a20b840e5826105b610dc12f45a3801200540038013084e10a4134804104120bfc0f384c1094a1264132826105e2168c0ec81bb05c6072c0e145a380120054134804103620b340dc825b038212140e4826b05c20c0c0eb82fd03ca0bba2d0c0010016002400a8003001e001c009842708520fac12782690082082417f81e7094e126c208826504c2092c178829303b20a6c17182a5039606140e1818f037606640d981ad0345167e000800b0012005400780070026109c21483990b3a14d4252849904ca098417781d705c116760048015000e004c2138429094e126c132826105de075c170459b801200540038013085209a4020820905fe0bd417b82fd05de0c0c13284c704d5) (q (ReplayFast.packedGroup 5 0xc24192842708520e641d683eb07860f2400b8215024a08ec11f8243048a093c1348131026609bc09a813904ee09fc0a2814d02aa05740b2820b024e04a41e7859b073a0c442d484c3094e126c208826504c2092c1488177054206040c58195033e06a40d781b7037e071c16f81d505da16b42ce81b905a206c40d581a1057a065c0c682b103060aac151825102f20a64149824d02ce0c6418985a702be16ac28082fd02ae017c0f282f5029e018c2cf8267028e016c0e4846908e60a0427982d90a7a09e412f80dd022a04ec07a811d026e039c07580f3022609c4136823d077e16942c98471082e159c215842d04a60cc412b459d8002002c00480150006003c003801300220e4c1ca8397084e10a41cc83ad07d60f0c1e48017042a049411d823f048609141278269026204cc1378135027209dc13f8145029a05540ae81650082082c0948209079e0bfc0f3859b073a16a4253849b08220994130824b05e20a440ec82e30396070c0e082db0392097c2ce81e505ee0bf413381f108d211d40f9853d01ba045407a811d01ce03ac07780f30226169c12682990b420a8c1698183036206340d581a1032d169e0048015000a085409281270b360c442d484c30b5a0c642d345a18002002c00480150006003c0038013000a0e4c1ca8397060a0c1c1848325084e10a41cc83ad07d6005c00f8215006e049411d823f048609141278269026204cc1378135027209dc13f8145029a05540ae81650082082c093820905fe079c2cd839d062216a424a84970986129c24d841104ca098412582f10522076417181cb038606ec0d981ad034606640c785a10532059c151815f03060ab40ab818d056609440a78197028e0afc1408279027604dc138826d047a0efc2d28593046211c420b85670af610ac216821304a6095c19884f28b4b004418483c9002e007410582110b361354223825d0a620ccc29d45ad8002002c00480150006003c0038013000a00441c98395072e0c24192842708520e641d683eb07860f2400b801d042a049411d823f048609141278269026204cc1378135027209dc13f8145029a05540ae81650082082c108812904120f3c17f81e70b360e742d484a709361044132826104960bc414881d905c6072c0e181bb036606b40d18199031e0c5c1a3824d0b420a640b382a302be060c1568157031a09440a78197028e068414081ab04f206c409d81b905a604dc0e082db04e2072412f826d0b3a0b84219823d05ee0ba429f83bf04ce098c06e84d5088e03d412e80e701d60ccc29d85308b5300040058009002a000c0078007002600441c98395072e0c9421384290862) (ReplayFast.packedGroup 0 0x800b00120054001800f000e004c002801107260e541cb8305060e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_6 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_6).2 = 0x21000000000000001000082005000048111000090000000040000810042000220 := by rfl
theorem last_6 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x21000000000000001000082005000048111000090000000040000810042000220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_6 ok_6
set_option maxRecDepth 65536 in
private def pr_7 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 5 0x92c177829103ae05dc17082a1039206040e0818b037206540d8819f03560b0c0d481a1035e065c15b81b705a206340df82d903060aac0e3825f0546094416f817908660754149853f05da059c05680f905ea057c05b810b04ce055c04f810708d211ec0a781470502050413a813704e209b411e83bf0b46149411c83910b1611b412c45a1800a00441e183c9002e085409282690082082c093812904120f3c17f81e505ee0bf413381f1060611a40fc82070a7a02b406680f9022a02dc06d810b023a023c04a809f0146029405d80c10192041c08985a1049a0c5418b8319063614022d0c0010016002400a8003001e001c0098393072a0e5c184832507360e7c213842908620e641d683eb042a00fc092823b047e0904122824f04d204c4099826f026a09cc09f827f028a05340aa815d02ca05b4020812904120bfc0f381e103b6167c14b82a10b42125c26184a709361044248826b04ca15f4130824b07160bc423d847505ca0a440ec81cd05320b8c0e282a3039606f40c181c30b3606340d68197034606840cc82b903560b140c781b1030a0ab416982a504a20a6c149816702be055c0a781470502050413a813704e209b411e83bf0b46149411c83910b1611b412c45a3870e0e0c1c0825d04b2095420b84070add1686000800b00120054001800f000e004c0088307064a0e8c213842908620e641d683eb07860f2400b801d042a049400682690082082c108812904120f3c17f81e704b614d4246848f0982129424c848b091209ac132857d04c20e2c178847b08ea07642a982e30a66072c0e181bb059a06ac0d08197031a0aac128846b085a15fc2b2845707f60fb42c2854e8b3f00040058009002a000c007801107260e541cb839b07320eb41f583c30792005c10a8125047608fc1208245049e09a4098813304de04d4139813f04fe05140a6815502ba05940b68041041604a410483cf05fe0c741bd824d052e0a840c0818b032a067c0d4859d03ca0bdc17e8267060611a4135853d098613040568535016e023a2cec003001e001c00983a3084e10a40ef81d90b3a096c16581b9038207242cf826108b610dc132825f05de0b6c0eb81d10395167e003801308520b8c17081cb03ae0b6c177825f08b209922cec0010016002400a8003001e001c0098393072a0e5c1cd839f084e10a41cc83ad07d608ec11f8241048a093c098813304de04d4139813f04fe05140a6815502ba0594253849b08220994130824b05de0a440eb829905c20a8c0e48183038206340dc8197036206ac0d0459b80120054001800f000e004c1d1842703660b3c0dd825b0386126c0e582e304c1) (ReplayFast.packedGroup 4 0xc6418d850500aa01ec0fc805900fa07c4025804d00e60bf429084bf0716168c12d82c9036e06fc0e3859b04c2126422d84370a6a099412f808f05b202dc0e480ad039e14f40ea846905da0bd4133459b8002002c00480150006003c003801307260e541cb839b073e10a41cc83ad07d608ec11f8241048a093c098813304de04d4139813f04fe05140a6815502ba05942d081df03b20b8c16f81cb03aa166c13284a508b2092c12f829105b605dc0dc82a1059606040d4818b033e06522cdc00100160054001800f000a00441c98395072e0c1c192839b07320eb41f583c30792005c00e821500560494006823b047e0904122824f026204cc137813504e604fc13f8145029a05540ae816502da05d414f820b042204a41e785a105de0bb40eb82e705ea0b8413381c908d2070416c853d0372097c05680cd022a0b2c23d8475016e036c08e81a9011e02ec06080c90226067c29a8195091a122c0c58553055214cc128846b085a15fc2b3843908ae089428e82628b4700040058009002a000c0078007002600441c98395072e0c24192839b073e109c2148399075a0fac1e183c9002e085401f8125047608fc1208245049e04c4099826f026a09cc09f827f028a05340aa815d02ca082c09483cf0b3e168424b84a709361044248826504c2)) (q (ReplayFast.packedGroup 2 0x6a40c0819f032a062a2cfc0010016002400a8003001e001c009800500220e4c1ca839707360e7c1d1842708520e641d683eb07860f2400b8215024a08ec11f8241048a093c1348131026609bc09a8273027e09fc0a2814d02aa05740b2816d02ea0a7c0bf8189032606740d3820b024e04a41e7859f062e) (q (ReplayFast.packedGroup 1 0x3c1c98395072e0e6c1cc83ad07d608ec11f8241048a093c098813304de04d4139813f04fe05140a6815502ba05940b685a10b3e093414b859d0542) (ReplayFast.packedGroup 0 0x800b0006))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_7 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_7).2 = 0x1000000000000001000082005000048111000090000000040000810082000220 := by rfl
theorem last_7 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000001000082005000048111000090000000040000810082000220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_7 ok_7
set_option maxRecDepth 65536 in
private def pr_8 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x5940b68175053e05fc0c48193033a069c2d681b7037e071c2d784850906096c278824b00860a4402c817700aa0a840c0818b032a067c0d482cb037207040e485b7049a16a40eb81d105c2072c13082db086e097a2dbc005042a0494093837f062e0c6418d85048b5300040058007002610a41f5824f04d2010410482ff03ce0a642d482a304ca060c178818d03b2065c0e981a1039a06ac2cf81bb059916be000800b00120054001800f000e004c0028011060a0c8c192842908620eb41f583c107b60f0c1e48017042a00c4092824f04d20104105812904120f3c17f81e70b5e075c0ee81e305f6168c0fb81f903f607fc2db826505e20bbc0ec82e903ca0bdc0e982fd04ce073418184690b3e09ac29e81bb097a131427684eb09d2139427180ad019a03e40d98263016e036c08581ad068e024404a80a30192041c0d185b10a9e15f40cc824b087a0edc23a847b0afe063c148858b02ee08ac1508181031606540cf81a90b6609342d3829905a60a8c12e8183055a06341598251032e10ac21682bf04a6095c1a7833d069a14322d9c0090006003c00380050782103c00f8215024a049c18c831b0a0216ac19a821304b6097429b836506c20b4c20281b10586096428a83530a2516de000800b00120054009800500220fac1e183c9002e0854092824f04d201041058129079e12bc26384a904d60c0c17e81e505ea166c13381b908d206c429e81ab015a068405b8197013206340c182a302f216dc14685b9049a0c5c2d985b5049116e6000800b07d6093c14b85a7054206a40c0819f032a062a2dbc003001e00141ed816f05260a64125824d062e16c22dac3c307d215622d8c00100160024001800f07d6103c10a8125049e049c1d2835b06ba0d5c12d85ab05420a5c12683190a09168e0048015000e004c214826903e20c0417e826b03ca131c17782648b5700040058009002a001c009800500220c141928427085210c41d683eb07860f2400b8215024a09a4020820b024e04a4104830d079e0bfc0f381e103b606040c58195033e06a416581b90b36079417b82fd04ce07c4181846903ea09ac29e84f7098e131427280ad019a10e41328261016e036c17882e5014603240ec82e9039a15f4131859f08ea11ec2bf834f03760b340d581a1032e063415882ab04a610ac128459b800e004c21482ef0b3609940e5845905b6097a2d7c0010016002400a8003001e001c00980050022109c21483eb07820f6c1e183c9002e08540118125049e09a4020820b024e04a41e781d1039616bc0e481cf05c2075413084a3098a116c21b849d04d6099412f830305da0b6c17e81b903ca0bd40d8859d04ce06ac0fb81f908d2068429e8197015a063405b8183012a0a8c2a7817904320fa42d58249051a05bc1498299049609341ad8317063214122d5c0090006003c00283db042a0494093830f067e16cc2d5831706b209341258299052116be000800b00120054001800f000e004c002842708520fac1ed8215004204941278269024e070416c81b904be06c421b84590356098413281a105be065c0ea818d05da060c15181790b5e12f427684eb0b46085c187833f0b6216d4148824b06b20d5c27e807903ee01f40f8806f05fa079417a82ef04ce0b9c272826306a20d1c27c45b58002002c003800500220c941f583c107860f2400b8215024a093c105812702520f3c0bb829905420934155831706360944282843300aa14fc02c80ad008a011c05b84ff012a0d542a783b709f1168e001800f00220f6c20783c30792005c10a8125041604a41e785a304b60e941258293051a09241ea83d90aae14f404c80b7015916ce0048003001e0f6c10a8021024a049c0948217061e0cfc2d884fd07960d64282824b049a0a6414845b18012000c00783db06420d74126824b05320a422d7c269008209ac2d2830305f916b6000800b0006003c1f583db081e093c0d782c90352096c0cf83a5032a092c0c5829103020a840bb45ab802a001c0098011084e10a41e083c30792005c10a8023024a082c09483cf039e0b840ea82610946116c24e826505da167417a81f704ce13f423482190a7a153c05680b7012916a6000800b00120054001800f000e004c1f583db049e09a402084c708b2168412f81ab05b606840e581970b3606340f2818305fa0a8c181829904d60a44241824a8b4f00040058003001e0fac1ed840f049e06c416581ab04b606841d2819704960634148818305460a622d2c0150006003c00380130022109c1ed840f07860f2400b8215024a082c09483cf04c20b7c17081d503920bb416c82f504be099c22c84690b1a14f405480b70159168e000800b00120054003801300220c9421383eb07860f2400b8215024a093c1058129079e12f426284ed04c20b840e481c105b206e412f82cb0352067c0ca818b03020aa4150825102ee10cc0b7853f051a02b412480b707aa0f6404c85568b43002400a8003001e001c0098427081e09a4020820905fe079c0f081db098e116422d825f04c20b6c17282e1039607340eb859b05ba07940dd82fd059a0c0c12d848504d5167e0038013084e070c16e81cb04be0b8c21b82608b3b002400a80070026109c13482ed05de078c0eb82fb05c20c0413084c504d5166e0038013084e10a40ef82ef03b20994171845b04c1) (q (ReplayFast.packedGroup 6 0x103c1e183c9002e08540188125048a093c13480410416049c0948209079e0bfc0f385c105e20bbc0ec82e903ca0bdc0e982fd04ce073418184690b3e09ac29e81bb097a131c26284ed09d6139427180ad01ba03e40d98263016e03d408581ad068e025405180e7020e068c2d8854f0afa066412583b7077211ec23a818f0b16061411582a505360a4c0b3815f02ae053c0a382810282169c12d85210b56021c188808b00fe13c22d3c00100160024001800f00220e4c1ca839706120e641d683c10792005c00f823b047e0914098813304de04d4105836306ca0e84120827304ea04fc09b827f04e20514136814d047a0554295815d0426059428d85a705a609722dfc0010016000c007800700260e4c1ca839708520e641d683eb081e08ec11f8245049e04c4099826f026a17042d681d10b86072c13285b303720b442df824d052e16e41508165030205740c58155032a05340cf8145035209fc165813f04b609cc1d082408b7f00040058009002a000c0078007002600140088309064a109c1f583c1081e0f0c1e480170036007410a802b024a093c134820b0422049c09483cf0b8205d414f85ad036e06fc0e3831706320c6c2df830b0656083c280808503f2022c0f8808305fa07942ce81c905b2097c21b85b504c212f427684eb09d20b7c0ea82ed05ea099c234847b08ea138c29e825d015a033406e80f9016e036c07a810b011a024404a80c901ce03ac08385270a6e153c2c58539087a0ee42bf852d08160894128851705520d8c0c5825b032a0b2c0d4819e8b7f000400a800700260044183842707860f2400b801d042a00c409282690416084409483cf0b5a06dc0df81c70b7e0eec282806703f201a40f8806505fa07942ce81c905b2097c21b85b504c213b416f81d505da0bd4133846908f611d4271853d04ba03e419a810b09de041c115858a8b3b073c2ce81d48b5f1404282830b077616ba2e1c0070026109c2d681b708b2116c12f826105b20b840e445ad8002002c001800f07260e541cb8399075a0fac207823b047e09141278131026609bc09a85c102ea0a7c0bf8189032606740d382c90b5a096c0b283a102ba09040aa8273029a04fc0a2827e8b8300040058003001e0e4c1ca839707320eb41ed823b047e0914098813304de04d409c813d04fa050c0a5815302b6058c0b6828f02ca092c0ae839d02aa09040a68273028a09fc09f45bf8002002c0048003001e001c009800507260e541cb842708520e641d683eb07b6103c10a8125047608fc122824f026204cc1378135027204f413e81430296054c0ad8163024e16bc1ce83a10622092c12d828f02ea0a7c0bf8189032606740d382c9036e06fc0e385bd0a42012c02c804f00aa16fc0e881cb0b6606e416581a9033e06540c5818105420a5c126831706320c4c28045bf8002002c004801500260044183832507d60f0c1e48017003a08540188125049e09a4020820b0422049c09483cf03ae07742df84ad095e131c135830305fa079417a859b04ce06e423482cb0a7a06a407c819f02160654083818b03020aa41508251052e11cc126858b06320c4c11584ee8b7f00040058009002a001c009800500220c1c2148431075a0fac1e083c30792005c00e82150062049412782690082082c1088127025208241e782ff03ce099417882ef05d2079417b82fd04ce0c0c234826b0a7a12f426284ed09d6139405680f904c602dc0858347012a028c083854f0afa0edc23d84750b56162c150822b052e093418c831309dd16f6000800b00120054001800f000e004c008832508520fac1e083db081e0f0c1e48017042a008c092824f04d20104105812904120f3c17f81e7097e0e2c2dd81d703ba16f41268297054206040c58195033e06a416581b90382166c0e481e505ee0bf413381f108d207cc103853d015a03e405b810b011a025405481070b4209942c682f1094610dc24e81d904be153c0e9821907ca073429382dd03760b340d582c30342065c15b818d055609441fd840704aa09641c283910a4916860008015000e004c1828307064a109c134804104120bfc0f381e103b612b4257845908b6168412f826103560b940d082bd039a065c16e818d05a60aac12884730b1611c4235825d04ae0ccc19d84f28b7b000400a800700260044183832508520f0c1e48017003a0854018812504d2082c108812702520f3c18c85b70626019c0fc806903e2019417e84ef03ca0bd4115859b05de099c0dc826508d20b2c25684af0a7a06a407c819f02160654083818b0b160aa423982508b7700040058015000e004c0088393072a0e5c213842907320eb41f583c107860f2400b8215024a08ec11f8245049e09a4098813304de04d409c813d04fa050c0a5815302b6082c0938129079e07440e585b303720b2c0d4819f032a062c0c082a102ee0a5c148824d05160dfc18c85b700aa07e402c81f1008e0bf42da825f05b207240e782e103aa0984251845b093a099417682f504ce11a429e80ad016e02542a783e904920cfc1c784fe8b6b001c0098429086e11642d282648b67001c009842703820b6c0e4825f05c210dc13045af8002002c00480150006003c003801307260e541cb842707320eb41f583db081e08ec11f8245049e04c4099826f026a0904139813f04fe05140a6815502ba) (ReplayFast.packedGroup 4 0x8fc122824f04d204c4099826f026a04e409e827d0286052c0a9815b0082082c093820905fe079c2e08175053e16b40db81bf038e16fc25f84850906096c12583110b7a168410782650b1a149c17884a3086e12740ec825f0a9e074c1f481cd05ba06ec16681ab058606840cb818d03060aac15182510532101c148825905160ca412445a38002002c00480150006003c002801107260e5419283eb07820f6c20783c30792005c00d8215024a093c134820b024e04a41e785c102ea0a7c0bf8189032606742d681b7037e071c2df84bf07161214241825b04960c6c2db837f00aa07e402c81f10086013417e84f103ca0bd42de859b04ce083c0dc8469059614f40d482c1015a067c05b8195056a02340c58527055209441fd840704aa09641c883850a4916fe0028215024a09a409385bf03ae07740f182fb0b4607e4100859f049a0c5c18c831b0a020c4c2d7459f8002002c00480150006003c003801307260e541cb842907320eb41f5840f047608fc122824f04d204c4099826f026a01042e08297054206040c58195033e06a42cf8265098e09ac18182fd03ca166c0dc85b90596059412d815d07420554120814d04e6051413f813e8b3f00040058009002a000c0078007002600140088393072a0e5c213842908620eb41f583c107b6))) (q (q (ReplayFast.packedGroup 3 0x99c234853d015a02dc04680950a4e153c20383e904b20ca412445a38002002c00480150006003c0088393072a0e5c1cc83ad07d60f6c20783c30792005c10a8125047608fc122824f04d204c4099826f026a0104105812904120f3c17f85c10b7e1214241825b049607742d1824d052e0a840c0818b032a067c0d482cb037207042cd81c903ca0bdc17e826703e211a40f9853d015a03e405b810b011a025405481070b7a0904139813f04fe05140a6815502ba05942d482908b7b00040058009002a000c0078007002600140088393072a0e5c192842907320eb41f583c107b6103c1e183c9002e006c10a81250476) (ReplayFast.packedGroup 2 0x50c0a5815302b6082c09483cf0b8205d414f817f0312064c0ce85ad036e06fc0e385bf097e1214241825b0496168c0eb81d10b76170c0e5820f04ca16cc0dc82cb03520b040cf81950316060415482a104a205dc14b8291049a0a2c2db81f903e20bf42da85a504be128c24e82d90392073c0ea82ed05ea)) (q (ReplayFast.packedGroup 1 0x1c009801107260e541cb832508520e641d683eb07820f6c20783c30792005c00d8215024a08ec11f8245049e09a4098813304de04d409c813d04fa) (ReplayFast.packedGroup 0 0x10016002400a8003001e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_8 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_8).2 = 0x21000000000000001000082009000048111000090000000040000810042000260 := by rfl
theorem last_8 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x21000000000000001000082009000048111000090000000040000810042000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_8 ok_8
set_option maxRecDepth 65536 in
private def pr_9 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x183a9001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_9 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_9).2 = 0x8000000000000000000000000000000080000000 := by rfl
theorem last_9 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000000000000000000000000080000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_9 ok_9
set_option maxRecDepth 65536 in
private def pr_10 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 5 0x94c105859b024204941e183c902520f3c2ce81db0b3e168426284c30982098412d824b05ca07340e281bd059e06b40d181990566169429a827f011e03a40a280b701ea053405680df02aa14fc2be815d08660594128829105560a840bb45a18002002c00480150006003c0038013072e109c214848709020eb41f58245049e094c020859f04ca09ac18181ed03ce0bc40ec81d3039a168424c841107b6098412d85a505c609fc0e58145038605340dd8155059a05740d58165034205b40cb817505620a7c0c0817f05420abc0bb8297032a05bc126819f02ce06a40af82cb02ae06e40a781c1028e072414082e10b46075c0fc82ef060207ac0f245a18002002c00480150006003c003801307260e541cb8427085211fc1cc83ad07d608ec11f8245049e094c098813304de04d409c813d04fa050c0a5815302b6058c2cf826504960a3c0ba829f02fe0abc0ca819f0352168424d840f04c20b8c0e581c3037606cc0d681a303320acc0c182a302f20a4c0b3815f02ae053c0a382810b4a09fc0a2814d02aa05740b2829102ee0a64150824d0302168c15881f9032e0c040d081eb035607940d882ef0372075c0e082e103911696000800b0006003c1c98395073208ec11f8131026609bc09a8139027e09dc1398243073609022d1c001001600141c98395073208ec11f8131026609bc09a859b023e04940938367062e0c6428083150626090c120827904e51686000800b00120054007800700260014008842909020e641f580170046093c129820b0b36047c090812507860f24093812906ce0f3c2cf826504b60b2c0dc81c1039216842518437093a097c16e82db0376072c16681d10356075c0d082ef032e079417b82b103d6099c0c0830108d20a840fc853d052e02b412680b7062e0c6404780950a0a14d410c83c10a9d168600a8007002600442138429002e082c2cd8121024a0f0c1e48129079e167c13282610b1a0b8c17080a90396075c05b82db05de02b412f82f70a7e11d4133459f8002002c0048015000e004c0028393072a0e5c2138487090211fc1cc83ad07d608ec11f8245049e094c098813304de04d409c813d04fa050c0a5815302b6058c2cd811f024a049c1b3859d03b6131c25384a508b2116c135825b0496097c130828f05ca05d40e6829f05ba05fc0dd82af059a06540d5819f034206a40cb82cb056206e40c082db0542072c0bb829705c60a4412681d902ca0c5c18c81df02ba07940aa81eb029a0c040a281f904fe140409f831304e609022cec009002a001c0098429090e010410481ef03d2078417981e704ca07b4263830304d5166e09582210245) (ReplayFast.packedGroup 4 0x7d42d381cb05c6076417582f105f2099c23484e50a7a098c0568375068e02dc27b8095076e153a2d3c0010016002400a800500220e4c1ca8397064a120423f8399075a0fac00b823b047e09141278253026204cc1378135027204f413e81430296054c0ad81630416166c08f8121024a0f0c1e4812702520d9c1e785a10986130427684e704b6092c1478175053e05fc1578195033e06a416581b90b4a168c0f681f103f2070c16d81bb04be0b340d581a1032e0ac40c082a9054209440bb829708660a44126853f05160c5c18c8505015a0c8405b824901320f641ea85568b4700040058009002a000c0078007002600140088393072a0e5c1828307084e10a4240847f07320eb41f58017047608fc122824f04a604c4099826f026a04e409e827d0286052c0a9815b02c6082c2cd811f024204941e183c9024e04a41b3830d079e167c13285a1098a130c26084eb09ce098412d824b051e05d414f817f055e06540cf81a9059606e40e081c905c2075c17785a507820ea40f382f705e2099c0ec82e908d2139427182e304c614f40e58375068e02b40e180b705a6025412e854f076e13dc029806d00b201f4021807709e20ccc1b784f28b4b00040058009002a003c003801300220e5c19284270862120423f8399075a0fac00b8245049e)) (q (ReplayFast.packedGroup 1 0xc142138429002e0104105820903de166c08f8121024a0f0c1e4812702520d9c18683cf0b3a167c13285a1098a13ac27382610b4a0f042d181ed03e2) (ReplayFast.packedGroup 0 0x8009002a001c00980050022)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_10 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_10).2 = 0x21000000000001001000002001000048121000090000010040000010002000220 := by rfl
theorem last_10 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x21000000000001001000002001000048121000090000010040000010002000220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_10 ok_10
set_option maxRecDepth 65536 in
private def pr_11 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x168c132824b051e16741508181031606540cf81a9035e06dc0df81c70b52125424b849b092612442cf826103960b7c0e181d503760bb40d981ad034616b429e80ad019a037407c8115016e036c07a810b023a023404a80990136027404f80a3014a029c05d80c10186031c06480e701d6041c089857d0b5e11d423d85b30b26134c2c582390b6a105429683b907ba10ec2bf85b7085a15a4203853307f616242a984670a9e08d42c245b78002002c0038013000a0c8c192842908620dcc1f58021005e00342cd811f024204941e181270252168c13282510abe0aac114818d0aee065c15c83d3034206ac0d881b90382072417081d705d20bbc13181e5068e0d440f58301040614741a582550ae215bc22183ef0812162410b85548b6b00040058007002600140088309064a10c41f580170046082c2cd811f02420f0c1e4852b0a620ee420b841d04a20aac0c681970572068412a82c5068a16142a782190ab611f423282590a4e0d042b045b38002001c009800500220c141918309064a10a41b980170056082c2cd81210792168c13284d50b6214c4112844704a20aac0c68197034206ac0d881b905a6070412e81c906e20b8428681d703f60bbc18081eb03c916c600e801f0422084c29d45af8002001c0098011060e0c8c18483250852005c105859b024204941e481270b46099413385950b2e0bd417b844f08a607ac17785310602075c26581fd05c207240e081b9036206ac16181a1057a065c0c682ab04a2159c2b4842d080e095c12c836d06ee0cbc28845ad800e004c0028011064a10a41b980170416166c090812507860f24093812906ce0f3c2d1826508d2117c133859705ea0bdc0f582ef0602075c10282e10392070416c81b904be06c42298457035614fc0d082bd019a065c06d818d01920aac2bf8251085a095c1b683770a4516a6000800b002a003c00980110732005c011820b0b36048409283c3079204a41e785a30a6a023c05e810f016e036c08e80ad019e034408c853d0b1a0f64251849d0a9e08642ad45ab8002002c00480150006003c003801300220e4c1ca83970852120423f8399075a0fac00b823b047e09141278131026609bc09a8139027a09f40a1814b02a6056c0b1820b0b36048409283c3079204a41e785a304ca0f6c207824b04b60a3c2ce82a10302062c0ca819f03520b2c0dc85ab0b5202ac07380b701ea02a406e858d0a7a10dc234825f04ce0b6c17b81cb05de075c0e845ab802a001c00980110852005c105859b024204941e183c902520f3c2d18265016a03cc05b80f5015203742c6853d086e11a412f826705b60bdc0e582ef03ae07422d4c0110612005c105859b024204941e183c902520f3c2d480b7015a14f423485950b2e104c22785308b5300540078007002600441848325002e082c2cd812107860f242d18095015216342518437093a153c12f83e705ba14c40dd82cd035606840cb818d0556094422384170b25168e000800b001200540078007002600140088393072a0e5c1838309064a109c243848108fe0e641d683eb003a003411d823f048a093c098813304de04d409c813d04fa050c0a5815302b6058c02082110b3604840928129079e16840ed84ad095e131c25384a508b2116c254826b04b6092c12f826106060a3c17281ed02ea073414f82dd02fe06ec0c482cd032606ac0ce81a1034e065c164818d036e060c16c82a3039205e4170829303ae059c0ee815f02ae053c0a382810282169409b827104da08f41df85a7015a033406e80f9016e036c07a810b011a023c04e80bb0182039c07981070a6a168c1ee859d05420604155818b04a206540cf81a9059606e416d81cb05c607640ef82f704ce11a4239858b0aa611ac299459d8002002c1c98395072e0e641d6823b047e0914098813304de04d40bb829102ca05740aa814d028a09fc09f827304820da42ce8001001600141c98395072e0c141838399075a08ec11f8245026204cc13781350b360494093836702ee0a5c148824d02ca05740aa814d028a09fc09f827304820c4c27945a38002002c0078007002600140088307061210c41cc83eb002e0074012800d041608442cd8121024a0f0c1e48129079e168c296852b07be10541d585930b2a149c2678447089a11a410d858b0ac2154c23785328b4f0004005800500220c941b983eb002e00e4127820b0b36047c090812507860f2409483cf0a7e14f4119846904ce0bd417b81eb03be0c040ec82e904060b8c0e582db03720b2c0d4819f032a062c0c082a90542094414b8451049a098c18b83510a3d168e000800b001e0e6405680dd016e03d4047809501ce03cc2d185348b3b014403b805900fa0124038859c8b4b00040058005072e0c1418383ad048a166c08f8125024e0d9c09d8275027e090413f8369028a05340aa815d02ca0a4414c824d062e0c64189850109e6017c031805a8b47003c0088309002e082c2cd812107860f24296852b082a0f9c2c984d10a9d16860048015000e004c2148487008208240f781e903c20bcc0f3826503da131c181826a8b3f002400a80070026109c21484870082130c253849b04d60994130830305c607b40ec81e705e11676000800b001200540038013000a0e4c1828323084e0dcc24080270a1a142c193821d0a0d166e09682210245) (q (ReplayFast.packedGroup 6 0x142c15b8225066e08742b882548b3f00040058009002a001c009801107260e541cb8427085210c4240847f07320eb41f58017047608fc122824f026204cc1378135027204f413e81430296054c0ad81630082082c10481ef0b36048409283c3079204a41e785a304ca16ac26284c30982098412d824b051e16741508181031606540cf81a9059606e412f857d05b6028c0e580b705c602b40ec853d05e211a417c82668b5700040058009002a003c003801307260e541cb8309084e10a42188487090211fc1cc83ad07d608ec11f8245049e04c402085a304ca09ac18181ed03ce0bc40ec81d3039a16cc0dd85ab047a09b41388137027604fc13f8145029a05540ae816502da05d414f817f0312064c0ce81a70b3e096c16682c9035606dc0d081bf032e071c0c6818305461694125848d0932122413082df03aa0bb42d7825f0afa0b6405181c9016e0b8405685a68b5f00040088305002e0034105859b024204941e183c902520f3c2d7845308ae14fc06680db017202fc29485468b5f001c00984290b4609942d7847504ce165c17b80b505de02dc0eb80a30b6916be000801300220c1400b800d0416166c090812507860f2409483cf0a7e02b406680dd022a02dc06d80f5023a028405480b9017602fc06080c701e6044c29485470b2e164c231846909a616ba2cfc0010016002400a8003001e11fc1f5824f0822092c2d282a3030606340cb81a1035606c40dc81c10b3e07222d5c59b02420efc2d545af8002002c00480150006003c0088397060e0c942408399075a0fac00b801d005a00bc0068245049e082c108859b024a04a41e785a304b61634166848d07b6122c0d585af0aa6068413f8533032e0514114818d029a05540ae816502da05d414f85b705c207240e081b9059606a40cf819503160aa4128842d0b62159426684070af2089c2ba45b78002002c0038013000a0c14192842906e60fac015824f0b36047c0908125024e0d9c18685a304ca075c17482ef04c607941a3835103d60c040fa81f9040613dc28e83bd044a16c412882ab05420a5c12683190a0916c61928017041610b42b345b3800e004c21381c305ba072c12f82e3086e09822cfc009002a001c009800500220c94213842906e6005c015820b0b36047c090812507860f2409483cf0b46099424d859f04c2072c17081c305b6075c17481bb05a6097c17781b303ca0bdc0d681eb04ce068c15f830108d211d423d81990572080c102853d031e033406e8115055a036c07a811d04a2032407981130b66098c2c9834706a214742698225069615a41fd82548b67001400883730b360494093812906ce0f3c22b84d50afe0974216837104ae0ddc29145a58002002c1cb83ad048a05e42d282930282059c140815f028e055c0a745ab8002002c0048015000e004c0088397064a10a4218847f075a0fac00b8245049e082c2cd8121024a0f0c1e48129079e168c13285ab0b5e09fc0a2814d02aa05740b2816d02ea0a7c0bf8189032606740d385b30b62099c17b82ef03ae07440e581c3037616dc0d581a1032e06342dc824b0b5216b42ce849b016a03cc15080b701ea0aac05180dd04a215f4219853e8b7300040058009002a000c0078007002600140088309084e10a424083eb002e007c127820b0b36047c090812507860f24093812906ce0f3c2d18265091e1264208848904c2096c17082c9039206dc0e082d9037e06e412f81c70596114c16f81a90a7e07540cf80ad01ba0bb40ca80b701ea0bd40c5809501ce07ac0c0854f06020a8426881f9052e14c41268213062e0c6428045b1802a003c0088309002e082c2cd8121024a0f0c1e48129079e11a426a853d015a037405b80f5012a039c07580f30b6216b4298848f091213442a745b7801200540038013084e12040d882cd0372096c0e0849b03920b8413045b38002002c0048015000e004c0088325084e10a4218847f075a0fac00b824f0416166c090812507860f2409483cf0b4609942d982670b2e0bdc05a80f305de02dc07a81d70146037429f85b5049616a42ce849b054209842be82e10866072412881c1055606e40c681b1032e06ac0d045b58002002c00480150006003c0038013064a109c2188481075a0fac2d18499082209842be825b05c210cc0e4825103820aa40dc818b059606540d4819e8b6700040058009002a000c007800700260014008830706120c942138429086212041cc83ad07d6005c00e801f00760034127820b0422166c08f8121024a0f0c1e4812702520d9c1e785a304ca11a429e80ad019a037405b80db01ea025405180a50176030406480e701e616b42c9848d091e1264208848b091209842be825b0a9e0b8c23a847b046a072c2a98585038614cc20e81bb0a5a14c4166843b042606ac2bf81a1085a065c128818d05560aa4150818b052e0654126819f062e0c640d48501059607e40dc8301038207ac0e481e505c20bbc0eb45af8002002c001800f07260e541cc823b047e04c4099826f026a04e409f827704e6090c1cd82408b5b00040058009002a003c0038013000a00441c98395072e0c1c1848325084e10a4218847f07320eb41f58017003a00ec01f800d047608fc122824f026204cc1378135027204f413e81430296054c0ad8163041608442cd8121024a0f0c1e48129079e) (ReplayFast.packedGroup 3 0x41c1df85350a9e0ee4296852b082e111c1d5858f0a4e11a423d840d0b1516be000800b001200540078007002600140088393072a0e5c1828323084e0dcc240847f07320eb41f58017004e00ac11d823f048a093c098813304de04d409c813d04fa050c0a5815302b6058c020820b041207bc2cd811f024204941e183c9024e04a41b3830d079e16840ed85ab098a130c26084eb09d2139c130825b04960b94147859d039a0a840c0818b032a067c0d482cb03ce0be40f6826703e2139423484e303ea07ec29e80ad016e023c04a809f0a6a0f042a783b709ee0d1c13182eb0b6606ec16982cd04ba06ac1b881a10a1a))) (q (ReplayFast.packedGroup 2 0x52c0a9815b02c6082c2cd8121024a0f0c1e48129079e16840ed85a304ca16ac26284c3098213b427584e704c2096c12582e5051e16740e682a10b3e16bc17881d90b6606ec16681ab0342065c0c6818305560a8c12885a5086604dc29f8271015a037407c826d016e03d4085823d011a023c04a80e701e6) (q (ReplayFast.packedGroup 1 0x2400a800f000e004c002801107260e541cb8309064a109c214848108fe0e641d683eb002e08ec11f8245049e04c4099826f026a04e409e827d0286) (ReplayFast.packedGroup 0 0x10016))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_11 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_11).2 = 0x21000000000001001000002001000048121000090000020040000010002000260 := by rfl
theorem last_11 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x21000000000001001000002001000048121000090000020040000010002000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_11 ok_11
set_option maxRecDepth 65536 in
private def pr_12 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xeb41f5823b047e091412781310b36047c092812706ce169413285ad047a09b41388137027609d409f824104fe0e6c0a2814d02aa05740b285a3049610441ed825b048609e41408147029e055c0af816702de05dc14c82a1049a060418b83190626062c280819503f2067c18081a903d60b2c0f281b905de07040eb82e10391168e000800b00120054001800f000e004c1cb842909020eb41f58245049e169413282930b460a440b382ef02ee057c0eb82a102ae0b840c0814f0392062c0a381c1032a0a040dc819f04f206a412182cb081e096a2d6c0150006003c0088309002e007400f820b0422166c09083c90b4a0fd42d6825f088216c42da859f0a5a14ac05a811b0832084c05b811d015204442c683db0a7516d600a800f0022166c0908125079204a41e785a50156032c05b80db015202fc2c6848d0912151a2d9c0110612005c105859b024204941e183c902520f3c20084330a5a14fc07380f501b916c600a800f0026004400b820b0b36048409283c3079204a41e78495092216c420c84490b26036407980db01ea031406e856b086a14fa2d8c0110612005c105859b02420f24296856d0196036c06245ad8002002c00480150006003c003801307260e541cb8429090211fc1cc83ad07d608ec11f8245049e04c4099826f026a169413282db037216b41208273027e09fc0a2814d02aa05740b2816d02ea0a7c0bf8189032606740d385af04b6104412585a305220bbc0bb81d705420b840c081c903160b640ca81b7033e06bc0d445af800e004c0088309064a10a400b820b0b36048409283c3079204a41e785a504ca0b2c16481a9036e067c16c81950392062c17082a903ae0944177840105ee14b413380e708d203d406e853c8b5b00040058009002a000c0078007002600140088393072a0e5c18483250852120423f8399075a0fac00b823b047e09141278131026609bc09a8139027a09f40a1814b02a6056c0b1816b02e60a740be81870322066c0d2820b0b36047c090812507860f24093812906ce0f3c2d28265073616b4125841107b6096c12182c7059609dc0da81a904fe0b5c0cf8145038e06540a682df031605540ea818102ba0bb4150816502da05d414b829f049a0aa418b831906260944280840103f214b418080e703d603d417a80dd04ce11a429e45ad8002002c00480150006003c003801307260e541cb842909020e641d683eb047608fc122824f026204cc1378135027204f413e81430296054c0ad81630b4a099414785a302ea0bbc14f81d702fe0b840c481c903260b640ce81b7034e06bc16481a904b6067c20781950486062c13b818104fe0a840a28177029a0a440aa816502b916ae000800b001200540038013000a00441c98395072e0c141838309064a10a4240847f07320eb41f58017006608ec11f8245049e04c4099826f026a04e409e827d0286052c0a9815b02c6082c2cd811f024204941e4812706ce169413284a10936126421b849f04b6092c12f828f052605d40b3829f02be055c0a78147050205042d485a305de075c0e881cb05b606e416581a9033e06540c5818105520a841288177052e0a441268165062e0c640ae8155029a051413f813f027609cc09b824104e20c4c1368501047a017c1fa840100c614b402d80cb09e6036c11680c50ad916a6000800b0006003c1c9839506120e6411d823f0262166c09083bf078208f41368271026e04ec13a827904820e6c12145a7801200540038013084e12040c1818d032e06840d581b1037207040e485a704c2126c21b825b04be0b3416e81ba8b4f001c0098011064a10a400b820b0b36048409283c3079204a41e785a504ca0b8c17081cb03ae070c16d82ef0376097c17b81b30882099c0d6846908f611d40d1853d033203340c780db055a0324128842b0afd1696000800b00120054001800f000e004c1c98395072e0c242138487090211fc1cc83ad07d608ec11f8245049e04c4099826f026a04e409e827d0286052c0a9815b02c601042cd81210b3a076c26384a7094a116422d826b04b6092c12f826106060a3c17281ed02ea073414f82dd02fe06ec0c482cd032606ac0ce81a1034e065c164818d036e060c16c82a3039205e4170829303ae059c0ee815f02ae053c0a38281028216941df83c1047a09b41388137027609d413c82410736090a2d2c001001600140088393072a0e5c184832507320eb41f58017047608fc122824f026204cc13781350416166c08f8121024a0f0c1e4812702520d9c1e785a303be076417181cb05b606e416581a9033e06540c5818105520a841288177052e0a441268165062e0c640ae8155029a051413f813f027609cc09b824104e20c4c1368501047a07e41fa8401060214b40f580e705ea03d413380dd08e614fa2d1c001001600441c9839506120e6400b823b047e04c4105859b024204941e183c902520f3c0f282f703d6099c180846903f214f406e80f501ce03cc2d0813704e209b411e83f50b3d1686000800b000a0e5c1d682450b36047c092812706ce04ec13a813f048209fc0a2814d02aa05740b282910532093418b8319062614022cfc0110612005c105859b02420f2429684190892164a2cec009002a001c0098429090e010410481ef03d2078417981e704ca07b4263830304d5166e09582210245) (ReplayFast.packedGroup 5 0x52c0a9815b02c6166c08f8125024e0d9c2ce81db0b4a09942d584c509861304130825b04960b9414781cd02ea0a7c2d681e705e2076417185a703960a8c0e1817903760a4c16681670356057c0d08157032e053c0c68147050205042d4813704e209b411e83f50b5e097c2d9825105520aac0c582a1032a05dc14b819f052209340d48165062e0c64165815d03720b4c0aa81c1029a07240a282e104fe075c09f82ef04e60bdc12082670626138c280825d00be0dbc031805b09e516be000800b00120054003801307260e541cb8427090211fc1cc83ad07d608ec11f8245049e04c4099826f026a04e409e827d0286052c0a9815b02c616ac26284c30982098412d824b051e05d414f817f0312064c0ce81a70b5a0b6c0dc85ae8b5300040058009002a00140088397060a0c1c192848108fe0eb41f58245049e166c08f8121024a0f0c1e4812702520d9c18683cf0b56130c26084eb09ce096c12585ad027609d42d0813f0482017c13f8063028a016c02e814d02aa05740b2829102ee0a64150824d03020aac18b831303160944279819506f20dac0cf82bd09ee095c0d483b708060b2c2a781b9012a0b6c05b825f0166110421984610afd16b6000800b001200540078007002600441c98395072e0c241928427085210c4240847f07320eb41f58017047608fc122824f02620104105820903de166c090812507860f2409483cf0b4a09942d584c509861304130825b04960efc1e0823d0a6a09b404780e904e202dc07a8137015a037c09d853f0afa04fc23a843304fe099c128814505f20534178815503b20574171816503960a440e1817703760a8416682ab035606340d081968b5700040058009002a000c0078007002600141cb84270852121c240847f075a0fac122824f0082166c08f8125024e0d9c2d2826504d60c0c0f681e705e207640e981cd0b4e0a8c0bc817102d205840ac815102920a0c2d5826105c6072c2d6814104f60a040a3814f02ae057c0b3816f052605dc14c824b0542093420883db03020c5c18c825b0486062c18a81950a02067c0fc81a906020b2c0f581b903ca070417781c903ae0b822d6c0010016002400a8003001e001c009800507260e541cb83090852120423f8399075a0fac11d823f048a093c098859b023e0484092812706ce169413285ad077e16a411e828104da051c138814f026e055c13a815f0482059c0b7829302ee0a6412582a1049a10440c0831706320c4c12d818b0a0206540fc819f060206a40f582cb03ca06e417781c103ae0b840e445ad8002002c00480150006003c0038013000a0e4c1ca8397061210a4240847f0732)) (q (ReplayFast.packedGroup 4 0xeb41f58017047608fc122824f0262082c2cd8121024a0f0c1e48129079e16ac26284c3098213ac273826104b6092c2d685a703da07c40fc85a9054206040c58195033e06a416581b90b3a0b8c0e581c305b606ec12f82cd035606840cb818d03060aac151825102f210cc149853f02ce02b40af80b702ae02540a7854f028e0ee414085b3028208f42d0826d026e09c22cec001002a001c009800500220c1421480170082082c10481ef0b36047c090812507860f24093812906ce0c341e7859d0b4a09942d584eb09ce16b42d381ed03e207d40ec82eb05e20be4133846909ca14f413180ad06ea0d1c05b84f7012a0edc2a745b38002002c0048015064a12041f5824f0b56130c12d85ad0b520a840c0818b032a067c0d482cb0372070c16d81bb04be0b342d981ab04a206841558197031916a6000800b001200540028393072a0e5c23f8399075a08ec11f8245026204cc1378135027204f413e81430296054c0ad81630b36047c092812706ce16ac260824b051e169c0f681f103f205dc14b8291049a059418b83190a020574189815504820534139814504fe04fa2d3c0010016002400a8007002600140088393072a0e5c182830706120c942138429090211fc1cc83ad07d608ec11f8245049e04c4099826f026a04e409e827d0286) (ReplayFast.packedGroup 1 0x2002c0048015000e004c002801107260e541cb8309064a109c240847f0732)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_12 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_12).2 = 0x21000000000002001000002001000048121000090000010040000010002000220 := by rfl
theorem last_12 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x21000000000002001000002001000048121000090000010040000010002000220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_12 ok_12
set_option maxRecDepth 65536 in
private def pr_13 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x1)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_13 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_13).2 = 0x4 := by rfl
theorem last_13 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_13 ok_13
set_option maxRecDepth 65536 in
private def pr_14 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x15)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_14 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_14).2 = 0x400000000000000000000000000000000 := by rfl
theorem last_14 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400000000000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_14 ok_14
set_option maxRecDepth 65536 in
private def pr_15 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x1)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_15 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_15).2 = 0x4 := by rfl
theorem last_15 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_15 ok_15
set_option maxRecDepth 65536 in
private def pr_16 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0xa840f2829703d60934180831906260d240fc85008b3f002400a8007002600441c98395072e0c241928427090e11fc1cc83ad07d6005c10f812f047608fc122824f026204cc13781350082082c0918129079e09cc09f827f028a05340aa815d02ca05b40ba829f02fe06240c9819d034e0b240db81bf038e167c13084c5093210dc135824b04be0c0c14881ed02ee079c15082f1030207640c581d3032a07340cf82dd035206ec16582cd037206ac16d81a10396065c0e8818d03ae060c15582ef0546094417b817904ce0a4c234847302ce057c0ab814f028e0a040a08275026e09c4136823d07ea0f1c20085a70a85167e004801500220e4c1ca839706120c94243847f07320eb41f58017043e04bc11d823f048a093c09880410416048c1048127025207bc1e7859d03b60b9416f81cd03aa071417681bd059e06b40d18199031e0614152859f04d61314260824b052205dc1508181031606540cf81a9059606e42d2826705f20bc40ec82e30396070c16d81bb04be0b3422081ab0342065c0c6818305560a8c1288179085610cc149816702be055c0a781470502050413a813704e209b411e83f5078e10042d385430a7e117c1f8857f0ac6032406d80d28b4f003c1848399002e082c05680dd016e03d404780e70a6a0e9c29645a5864a087c0978123025211a427185a50b520944155818d032e06842d381ab040a0b340f881bb03da070c0f381cb05e2076417145a9800e004c0088431075a0fac00b821f025e082c0918129079e11cc2a180ad019a02dc06d80a3019215f4220847b085615fa2d3c00500220dcc00b821f025e082c091812702520d9c1e781a1057e06ac16681bb05aa0b7412e825f06e2110423a847b0a46150c1bb80cd04ae036c21780c90afd1696002801107260e541cb830907320eb41f5821f025e08ec11f8245049e04c4091812706ce0f1c1e2823d04da09c409b827502820a040a3814f02ae057c0b3829302f20a6c151824d03060c640c68197034206ac16681bb05aa070c12e81cb066a0b8c28081d903f20bc40f881ed03cd167e0028011064a0fac00b821f025e093c020820b0246049c0948367079e0c0c0f681e705e2076417181cb038606ec16681ab0342065c0c681830546167c13384690b4a05dc14c82a1049a06041558319031609440ca8473033e06a416581b905a6070416d81c904be0b84220847b0856075c2bf82ef0192079406d81eb019a034c18085430a8207e41e283f10a02158c19a841b04b916960048015001e001c009801107260e541cb8309086211fc1cc83ad07d6005c10f812f047608fc12281310416048c09483cf02de0a440b3824b02be123424c848902ae053c0a38281028209d409b827104da08f41fa83c70b4a15f405180b7015602b4057853d0a8e0ebc21f852c8b4b004400b821f025e082c0918129079e110423a85470a8602fc06d80cc8b3f002400a8003001e00140088393072a0e5c184847f07320eb41f5821f025e08ec11f8245049e04c4091812702520d9c1e782f505ee07ac177830103ae07e417081c903820b640dc825f059611040d4819f032a062c0c082a102ee0a5c0b78291049a059c146824b0632057c246848f07b612240ab8287029e051c140814104f209d41218137062a09c4281850104da0c7c18e83c5047a092412383f507ae0efc2a38549015e02dc04a45a3801200540078007002600441c98395072e0c241928427090e11fc1cc83ad07d6005c10f812f047608fc122824f026204cc1378135027204f413e81430296054c0ad81630082082c0918129079e16740ed84ad095e131c252845908b612ac135824b04be0984181828f05ca07b40ba81cd053e0b740bf81bb03120b340c981ab033a06840d38197059206340db818305b20a8c0e4817905c20a4c0eb816703ba057c0ab814f028e0a040a085a3048209cc13a859f027e04dc29a827f04e2023c0a2826d016e053411e80ab015a02d40aa83f5078e05740b2829102ee0a841558251080214b41d7853d0a7e11a422885968b470014182830707d6087c097824f0246049c1b383690b46099c17a82f703d6077c18081d903e60b8c27981cb06260b6c12681b9052e0b2c15081a90302067c0ca818a8b4700140088305060e0c941b983eb002e087c097824f0416048c093812906ce0f3c23485a1060207ac0f281df03b20b8c0e582db03720b2c0d4819f057606540c5818105520a84128829708e6093418c831309e6016c04080630116017c04485010a460f141bb854304ae03e4235810b020e162a2d0c005060a0c1c192837307d6087c097824f0246049c1b381f3040a13cc291831306660ddc126829705420604155818b04a20654239819f057a06a412b82cb08d6100c169858b04ba035c21080db018e15e22cfc01107260e541cb8309064a0e641d683eb002e087c097823b047e09141278131026609bc09a820b024604a41e7827304ea04fc09b827f04e20514136814d047a05541fa83c7074e05740b2829102ee0a840c082ab031609440ca8401033e14b40d480e7059603d40dc80dd05b6072c17181d903be0bdc133846908e6150a2cec009002a001c0098429090e010410481ef03d2078417981e704ca07b4263830304d5166e0048015000e004c21484870082130c253826b04ca0c0c17781ed05ed) (q (ReplayFast.packedGroup 6 0x4c41058123024e04a41b383cf0b46103c208824b03060aac151825102f20a64149824d02ce0a340af8157050e053c0a38281028209e413a8243026e0c5413885010a0609b41e28317063e08f4123824907ea10041e183bf07b214b429e80e701ea03722d1c009002a000c0078007002600140088393072a0e5c1848427085212041cc83ad07d608ec11f8245049e04c412d85a304ca167c120839b06d216940ba829f02fe06240c9819d034e0b240db81bf038e169c1e383c5047a09b41388137027604fc13f8145029a05540ae81650b5a099c2d581f103da079c17881d90b3a093414b82a10302062c0ca819f03520b2c0dc81c1039216bc13084370b42097c0e582da8b5f002400a848708fe0fac12782e305c2072c0eb81c305de06ec0f282cd03d606ac18081a104d6065c260818d0496060c14882a3053116760028305060e087c0978123024e0d9c18c831309e6140402d806300bd16ae0048015000e004c0028305060e109c243847f07d6087c097824f0082048c093836703e616ac27981cb062609342d0826105c6076417881e703da0c0c2ce826b059a13040d5824b03420a440cb8299031a060c15145a180120054243847f07d6093c02084c5093209ac1258303052207b414c81e705460bc40c181d9031a16840cb81bb03420b340d545ad801200540038013084e121c020820903de0be417881d90b5a16ac0e581d105c6075c13082ef098a0bdc135830303d916ae0e181bb059a06ac0d085ab032e06322d6c009002a001c0098427090e11fc1f5824f03e207b417b82ef03ae16b413082df05c207540e482ed03820bd40dc81eb05960c040d4826b033e13040ca824b03160a440c082a102ed16b60048015000e004c24384c5086e09ac12f830105b207ac0e482f5039e0bb40ea45a7801200540038013084e121c020820903de169c13382f905e207640e981cd0b5a0984262843704d6097c18182d905ba07b40e481bb05ee073c16682ef03aa06ac0eb82ed0342074417a8197039607ac0c685ab060116b60048015000a00441828307064a0dcc24383eb043e04bc1278123024e04a41b383cf05be0b8c0ea81cb05da070c17a81bb03d60b340d581a1032e06342d581f1060207b413582f709d60bbc0eb82e705c207240e082d90372097c16584410352067c0ca818b03020aa41508251052e10cc215824d06320c4c279805b0102018c045805f01121404291834908ba098c2bf844b0192161c06d80d48b5700140088305060e0c941b983eb002e087c097824f0416048c093812906ce0f3c0f9820509e6148c189833308ba0ddc126829705420604155818b04a206540cf82bd0352095c165840303720b4c16d825d04be107c20d8441086615fc2b380c901b6034a2d3c009002a00141828307064a121c1f5821f025e093c0208123024e04a41b384690b4e070c0e585a103b20bc40f381ed03e20c0c2ce81f304d60b3427984c503560c4c2d481a1049a09440cb8297031a0aac15045a1800e004c21381d305c6073413082dd086e097a2cec009002a001c0098005060a0c1c2138487043e04bc0208123024e0d9c2ce81db03e20c0c0f9826b09e61314271833304c2097417282d5039a07122d3c009002a001c009800500220c141838325084e121c1f58017043e04bc127820b0246049c0948367079e06ec16681ab0342065c0c685a70a8602b406680dd022a02dc06d80f5023a028405180c901e2044c2d081ed03ce0bc42d582610942128c262843704d6097c16c81c9039e16b418081eb03ca0bbc0eb82e703a2072c16d81b9059606a40cf81950316060415482a104a20a5c1268319062613cc02d806300be14041a482630896161a2d6c005060a0c1c192837307d6005c10f812f049e082c091812706ce07cc10284f30a460c4c1998377049a0a5c15081810556062c1288195033e0af40d48257059611ac20182d30ace106c12e45a1801200540038013000a00442188373090e0e641d683eb043e00b409780410246049c0948367079e07c4181820504d6148c26284ed08ba15f42d084410afe089c21785728b57001c009832507d6093c0ec82e3039616ac126829705420604155818b04a206542d4819f086e06a412f82cb05b606e22d5c00500220c141838373043e04bc091812702520d9c1e78319062613cc02d808103e6018c045805f01121404291834908ba0ddc2d582e10392070416c81b904be0b2c220857f035210bc15d82568b57002400a848703ae0ba4177826303ca13940f5830104d5169e0038013000a0c141838325084e0fac10f812f049e048c093836708ea11cc23c825f04a2169c15482ab04c2062c1508195052e067c12681a906260b2c27981b903e60b6c0f881cb03da0b8c0f382f103b1169600480150006003c1c98395072e11fc1cc83ad047608fc1228131026609bc09a8139027a09f40a1814b02a6056c0b1816d051e0594125815d07b60554121814d04ee051413f45a7801200540028393072a0e5c243847f07320eb41f5821f025e08ec11f8245049e04c4099826f026a04e409e827d0286052c0a9815b02c60104091812706ce131424c826b04960c0c14781ed02ea079c14f82f1055207640c581d3032a07340cf82dd035206ec16582cd037206ac16d81a10396065c0e8818d03ae0ba415582ef04c6) (ReplayFast.packedGroup 5 0x480150006003c003801300220e4c1ca839706120c942138429090e11fc1cc83ad07d6087c097823b047e09141278131026609bc09a81230252168c26184a709361044135826504c2092c2d2830103d6079417781d705c207240e081b9036206ac0d08197031a060c15181790526059c0af8157029e051c14081410b3a09041398275027e04dc13f8271028a09b40a6823d02aa0f1c0ae8165052205dc15081810556062c1288195033e06a40d781b7037e071c16f81d505da0bd413384690b51167600480150006003c0038013000a00441c98395072e0c2419284270852121c23f8399075a0fac00b821f025e08ec11f8245049e04c4099826f026a04e4105812302520f3c2d184c3094e126c207841104d60994130824b0b4a0c040f581e505de075c17081c9038206e40d881ab0342065c0c68183054605e4149816702be055c0a7814705020e6c1b4824304ee09e413f813b028a04dc0a6827102aa0a1c136815d047a05941fa83c7052205dc14c82a1049a0604155859d0316094418b81950802091c0cf83c3077e06a429681af01ce06dc07a82d901ba097c219853e8b4b002400a8003001e00141c98395072e0c14183837308fe0e641d683eb043e04bc11d823f048a093c098813304de04d409c8123024e0d9c2d1840f0822092c0f981f9040a1694120839b06d213cc121852306260ccc13b8377049a09fc2cd8145032e05340c6815503060574151816505320a422d2c009002a000c007800507260e541cb837308fe0e641d683eb043e04bc11d823f048a093c098813304de04d4091812706ce168c208824b04e604fc13f8145029a05540ae8165052205dc15085a50a460dc41b6859b032e06340c1859f05460c6414c824c8b37002400a800f000e004c00884270852121c10f812f0082048c09483cf0b46125426184a70936124c135826504c20c0c0f681e705e2076417181cb038606ec0d981ad03420afc0d58257036206e416981c105b609740e4825f05c21104217846103ae166c133847509a615fc2bc80fd021604122d2c009002a003c00380130022109c2148487002e087c09780410416048c0938129079e168c24a84c3094e126c249826b04ca098418181ed03ce0bc40ec82e30396070c0dd81b3035a11741e683770b3e06340cb81a1057e06ac12b81b10372070416d81c904be0b84220842f03ae166c133846908ea15fc06480fd01b6042c06680d9020a150c2bc844509a6164a2cfc009002a000c007800500220e4c1ca839706120c9423f8399075a0fac00b821f025e08ec11f8245049e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_16 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_16).2 = 0x21000000000002001000002001000048921000090000020040000010002000228 := by rfl
theorem last_16 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x21000000000002001000002001000048921000090000020040000010002000228 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_16 ok_16
set_option maxRecDepth 65536 in
private def pr_17 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x92c181827303da04fc0f3827f05e205140ec814d05c605540e5815d03860594148817705420aac0c68197034206ac0d881b905a607040e482e103ae0ba417781e505ee07ac133830109ba136c100826304ba0d3419a85188b3f00040058009002a000c0078007002600141c98395072e109c2148399075a0fac26484bb097212d411d823f048a093c128826104ca04c4099826f026a01042cf824b06ba120c1ce826b04820c0c13981ed027e079c13f82f1028a05340aa815d02ca05b40ba829f0552062c0ca819f03520b2c0dc81c103920b840eb82e905de079417b81eb04ce0c0426e81f904c60d24282459f8002002c00480150006003c0038013000a00441c98395072e0c24213842907320eb41f584bb0972005c11d823f048a093c128826104ca04c4099826f026a04e409e827d0286052c0a9815b02c6082c2ce8129079e168c110812d051e05d414f82a9031606540cf81a9059606e40e081c905c2075c177859f0b420f141a485a905c6072c0e182db03760b4c12f82cd035606840cb818d05560a840bb829102ca05740aa8285029a091c0a283c304fe04fc13b813b04e604dc120827107360c4c1368243047a0f041fa85ab05e20ba41318453089214fc29680dd01ea039a2d5c001060a0c1c020820903de16742d182210256079c17c81ed04ce07c426d81f304ba0ce427945a9801200540038013085212ec1328041041207bc0f482f303b20bac178826305f2137413345a18002002c00480150006001c009800500220e4c1ca8397060a109c21484c9097612e41308265008208240f781e905e61674093830d0b46088409585a10386072c17181d905d60bc40f382f903da099c0f8830309ba07d40fc826b04c614042428483069e0c5418984f709e20edc03a84f500fa01aa2d0c00100160e4c1ca8397060a0c1c1cc83ad07d608ec11f8245049e0944098813304de04d42ce85a3044204ac0dd82d3059a06ac0d08197031a0aac1508177052205940ae8155029a051413f813f04e60904189850100be07e403181f100b607b427982f70672099c26d825c8b3f002400a8007002600142138429097612e413082650b3a168c110812b0b3e168418b837f0716141403d81f900fa07c403981ed03ce0bdc178826703b20ba426e84db05c6098c0e5834f03861474169834d04b9168e000800b001200540038013000a00441c98395072e109c2148399075a0fac25d84b9096e12d411d823f048a093c128826104ca04c4099826f026a04e409e827d0286052c0a9815b02c61674093811f02420f0c1e4859f04b61684241824b051e05d414f82a9031606540cf81a9059606e40e081c905c2075c17785a50b4e093418c83170b45169e000800b00120054003801300220e4c1ca8397060a0c1c213842907320eb41f584bb0972138426f8017047608fc122824f04a209841328131026609bc09a8041041608240f781e905e6076c17281cd038a166c0d681a30332063c15682a30b3a04a41e7829705320a8414882ab02ca0634159815d032e05540d082bf029a06ac0a282cd04fe06ec16a813f03860b7413981cb04be090417181d905e2079c17c81ed04ce07c426d846908ea07cc12e853d0666033427980db06760ce4064825704a610bc2bf45a58002002c0028393072a0e5c1cc83ad07d608ec11f8245049e0944098813304de04d42cd81ad034606640c782ad05461674093831b06220934120829904e60a4409f816504fe05740a281550299168e000800b00120054001800f000e004c0088393072a0c14183842708520e6425d84b9096e12d427084df002e0984132820b0b3a04a41e7837f0a0a015402f81f900b2018c0f8804300b607b40f382f705e2099c0ec84db08d20b8c29e81cb015a03340e182db016e036c0dd82d304be023c06482cd04ba11d429a857f03560cd41d481a1057a13c40cb84f305620cec19c8257085e094a2d0c0010016002400a8003001e001c009800507260e541cb842708520e641d683eb099212ec25c84b5047608fc122824f04a209841328131026609bc09a8139027a09f40a1814b02a6056c0b180410b3a049c135830303da079c17881d905c6072c0e181bb059a06ac0d08197031a0aac15081770b4205940ae8155029a051413f813f04e609041ce831104961484147804b052e0164126805506320c5c18985008b4300040058009002a000c0038013000a109c21483eb097612e425a824f04a20984132859d024e05b41488175052e092c14f824d06b60d741548319062e14140c581f9032a0c040cf81eb0352079416582ef0372075c0e082e10391167e000800b00120054001800f000e004c0028393072a0e5c213842907320eb41f584c9097612e425a823b047e0914127825104c20994098813304de04d4020859b035a068c0cc818f055a0a8c2ce8127090a0e841d2826b0482092c181827303da04fc0f3827f05e205140ec814d05c605540e5815d03860594148817705320a8412682ab06320c6c18b818d032e06840d581b103720b4c0e081c905c2075c17781e505ee07ac133830109b607e412e83350a01167609281228b37002400a80070026109c21484c9097612e425b826104ca010410481ef03d20bcc0ed82e5039a07140de81b3059e06ec12d81c3090a072c13582e3060607640f681e705e1) (ReplayFast.packedGroup 3 0x169c0ae83c3050a091a2d5c0010016002400a8003001e0e4c1ca839707320eb425a823b047e0914098813304de04d409c813d04fa050c0a5815302b6058c0b6828f02ca092c0ae839d02aa09040a68273028a09fc09f45a18002002c00480150006003c1c98395072e0e641d684b5047608fc1228131026609bc09a83a1074a09041258273052204fc0b2827f02ba05140aa814c8b3f00040058009002a000c007800700260e4c1ca8397084e10a41cc83ad07d6132425d84b9096e12d411d823f048a093c128826104ca04c4099826f026a01042ce81270b46088409583190b3e096c1b18365090a0e841d2826b0482)) (q (ReplayFast.packedGroup 2 0x52c020820903de07a417981db05ca07340e2859b035a068c0cc818f055a0a8c2ce85a3044204ac2d5859f049a0a6414b85a10542096c155818d032e06840d582cd03760b540e181cb05c607642d482f1046e0d3c0f382f903da099c0f8830309b6080c135825d09060e341a6824b0a3a0a441e2834702ca) (q (ReplayFast.packedGroup 1 0x4c002801107260e541cb842708520e641d683eb099212ec25c84b7096a00f411d823f048a093c128826104ca04c4099826f026a04e409e827d0286) (ReplayFast.packedGroup 0 0x9002a000c25a859b06b61694125459b8002002c0048015000e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_17 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_17).2 = 0x22000000000000101000002001000048111000090000001040000010002000220 := by rfl
theorem last_17 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x22000000000000101000002001000048111000090000001040000010002000220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_17 ok_17
set_option maxRecDepth 65536 in
private def pr_18 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x649)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_18 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_18).2 = 0x2000000000002000220 := by rfl
theorem last_18 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000002000220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_18 ok_18
set_option maxRecDepth 65536 in
private def pr_19 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x1214241825b04960b2c14781a902ea067c14f819502fe062c0c4818103260a840ce8177034e0a441648165036e057416c828504be091c219842b078615fc29f80c901b603322d5c0010016002400a80070026004421883ad07d60fcc25d84b9096a137c2d2812909620f3c228844b0b6215f405180df016e03d405680af016203b429f83c307e215142b183f70a8d16c6005801500220fcc27084df0b4a04a41e7842b0afe032406d80cd01a614fc1f885628b4f00040058009002a000c0078007002600441c98395072e0c141838309084e10a41cc83ad07d60fcc25d84b9096e12d427084df047608fc122824f04c20994098813304de04d409c813d04fa050c0a5815302b6058c2d28129079e169c0b2815d02aa05340a2827f027e09dc09d8273026e0904138839b073a0e84189826d0486092c12d8501047a0a3c02f81f9078e0e9c0ba806303e20a7c02d81ed02fe13cc0f3818905e2064c0ec819d05c6069c0e582c9038606dc0dd82cd035616c40d482cb03720b4c0e082db0392097c170843303ae0bbc17b826709b611a42d5825d0a860abc19d80cd032a036c15e80c904ae10b42bf45b18012005400380130022109c21483f3097612e427084df04c209942d28129079e067c15d8195055e16c40e482e103ae0bbc17b826708e611a42d085ab0a86094c16880cd06620b6c06d825704be0324216857e8b630054008830907e6138426f85a502520f3c0e082d905a2097c21985b104a610ac1fa84010afe14b406480db019516c600a801106120fcc27084df0b4a04a41e783390662097412b8413082e10b4298857f0196036c06445ab8022169409483cf09b6168412e833904a5169e000800b00120054001800f000e004c0028011060a109c21483eb099212ec25c84b7049e098413285a5024e04a418683cf02da05d414f817f0312064c0ce81a70b4e0e941ae848306ae096c282826b0592017c0fc81b700c60c040df805d03d6071c27b81e505be0bbc0ea81d705ce0bb417082f50392099c0e084dd0372098c165834f035204ac0cf8221032a048415783c90b42094a2d3c0010016002400a800700260044213842907d6132425d84b9096e12d4127826104ca169409483cf04960a440bb82a10302062c0ca819f035206bc0db81bf038e0b7c0ea82ed0b4e09ac242825b059606e40e081c905c2075c17785ab0a0201ec0fc807d03e201cc0f681e705ee0bc413381d905d2137426d82e304c6072c1c681c303760b4c166825d035606840cb82b10b5e04ac12982210b420f2409045af800a0d3c1a6851c8b5700040058009002a000c0038013000a0e4c1ca8305084e10a425d84b904c20994020820903de07a417985a5024e0c3419a8315062613c4021807500b201f4029805500d614141bf811f044204ac2d584f7069e16b417882f904ce137426d826304ba0bac16982e30396070a2d6c009002a001c0098427097209840ec82e905c6098c0e584d903860b4c12e45ab8002002c0038013000a00441c98397084e0edc27a45a78002002c00480150006001c009801107260e541cb830706460c24213842907320eb41f583f3097612e425b84e109be007c11d823f048a093c1308265026204cc13781350082169409483cf060607b40f382f103b20b8c0e581c30b4e0cd4109832d062a0c4c12082730b52099c17a82f703d60bbc18081d703fa0b840e481c105b206e4168825f03620b2c12e84330356096c0d082bd06c60d840cb818d03060a8c0bc829302ce057c0ab814f028e0a040a0827904ea090c09b827104da08f41e383a7082e14c406580db019215fc216850f04ad16a6000800b001200540018007002600140088393072a0e5c18283230612109c2148399075a0fac25d84b9096e08ec11f8245049e098413281310b4a04a41e784dd09b6097416882d3038206c416581c90356096c17081a106c60d7c0eb82e9032e0bbc131818d056207940c181eb05460c040bc81fb0526059c0af8157029e051c140814104ea04dc138826d047a0f1c2d08253069e142a2d3c009002a000c00380130022109c21484bb097212dc13082650b4a04a41e78501010a07e40458301010607ac0f282f505de099c0eb82e709ba136c1708263039207040dc82d103620b2c12e81ab04b606841b18365032e1464158834d04a604ac2d08221079204822d2c1250245168e0048015000e004c21484c90976099402085a304d60c0c0f681e705ee0bc413382e909ba098a2d1c0010016002400a80070026109c21483eb097612e425b84b5049e09841328041041207bc0f482f3090a120c12d824b05220a641518183031a065c0d081ab059a16740dd8267038613740e5826305d60b8a2cfc00100160fac12782970b3e0a840d48181033e06540c545a18002002c0048015000e004c21883ad07d60fcc25d84b909c2137c23984690a8602b406680b701b6028c064857d085615fa2cfc0010016002400a8003001e0fac25b84b5049e06c416581ab04b606841d2819704960634148818305460a622cec009002a001c00984270852132425d84b9096e09841328041041207bc17b82f903da0bc418181d904d60b8c24281cb04b6070c0dd82cc8b3700040048015000e004c0028305085212ec132804106020c0c0fa81ed09ee079c17b834f05e2099c17484dd04c5) (q (ReplayFast.packedGroup 6 0x7bc0f482f303b60b940e681c50b4a049c2d78121044204ac1d0831104b60b340dd82d5038609740e5833306720b8c27981d903e60bc40f881ed03cd16be00883c90b4300040058009002a000c0078007002600140088393072a0e5c18283070612109c214843107320eb41f583f3097612e425b84b509c2137c00e800d047608fc122824f04c209940988041042208240f781e905e6076c17281cd038a06f42d2812702520c3425883cf0b4e09342cf81b90382072417081d705de16840968221023e04841e185af04b60b3c0d681a30332063c0c282a50536166c120839d0622092c2d6826709ba11cc234853f015a033406e80b701b603d4046808f012a025c05180a50176030406480e70a6a15f42bf83c1085a14cc2a983d10aa20f541f4852707f60ff42d9854f076e0ee4296823d04da09c409b813b027e09fc0a2814d02aa05740b285a305220d1c1a882990546060c0c682b30572094c12a834f069613dc28e805d00c601822d9c009002a001c0098431099212e401d82350b0916b6000800b001200540078007002600140088393072a0e5c18283070612109c2148399075a0fac1f984c9097612e425b84b509c2137c00f802b047608fc122824f04c209940988041041207bc2d28129079e16ac2d3824d052e0a840c0818b032a167c0dc81c103920b840eb82ef05f20bdc2ce82f103da06ac0ec81f10606068415e82e303e6080c135819703960e2c0c682b103860b6c0c1825305a6097c1518433053214fc14880ad019a03740b280b701b603d40ae808f0192039c0aa85350afe05341e0842d028a095c13f8331027e13cc09d8213066604dc12e85ad04e213641a3834f04da147411e82250a61166e000800b001200540038013000a0e4c1ca8397084e10a41cc83ad07d612ec25c84b5007a08ec11f8245049e09841328131026609bc09a85a7049a167c0dc81c103920b840eb82ef04e604fc13f8145029a05540ae81650b4608dc1a383510b36099c2ce85b30356092c0d08291032e0a640c681830545166e000800b00120054001800f000e004c002801107260e541cb83070612109c214843107320eb41f583f3099212ec25c84b7096a138426f801d001a08ec11f8245049e09841328131042216940938129061a12c41e785a7049a167c0dc81c103920b840eb82ef03ca07ac23984690a7e02b406680dd016e036c07a808d011e025404b80a3014a02ec06080c901ce14d42be857f078210b4299855307a215441ea83e90a4e0fec1fe85850a9e0edc1dc852d047a09b4138813704ea05041408147029e055c0af816702de0a4c14c824b05460d6c241818304d60acc2cd82528b5f00040058009002a000c0078007002600141c98395072e109c2148399075a0fac26484bb097212d411d823f048a093c1308265026204cc1378135008216ac2d3824d052e0a840c0818b032a067c0d481af0b3e06e40e081c905c2075c17781e503d612141d083a504d609041258303060209cc0f68203027e079c17b827f05e2099c0a281d905d213740a682e304c605540e5834706a205740e18165037616a414881b30b5e0a640d682530546068c0c181990565167e000800b00120054001800f07260e541cb8399075a0fac25b823b047e09141278131026609bc09a85ab0b4e093414b82a10302062c0ca819f0352167c165816504b605741d0815504820534139814504fe04fa2d0c0010016002400a800700260044213842907d6132425d84b9096e093c1308265008208240f785a502520f3c2d585a7049a0a5c1508181031606540cf81a9035e06dc2d082670b620be412f82f105b207640e482e305c2072c0eb82db05de06e417b82cb03da096c181848504d5169e00285a5024e0c6c2d345b18012005400884c909c2137c2d28129079e10cc21585b10afe106c22580c90b22036c06c45b38012005400180070026109c21484c9097612e41308265008216ac1ad84830b4e09ac12683030b3e07b40dc82f703820bbc0e481d705c116ae000800b00120054001800f07260e541cb8399075a12d411d823f048a04c4099826f026a04e409e827d0286052c0a9815b02c605b41478165049605741ce815504820534139814504fe04fa2d3c0010016002400a8003001e001c009800500220e4c1ca83970612109c2148399075a0fac26484bb097212dc25a823b047e0914127826104ca04c4099826f026a04e409e827d0286052c0a9815b02c605ac0b9829d02fa061c0c8819b034a010410481ef0b4a049c09483cf0632169c1e283b5062e0d2408f8221025604b42d0826705f20bc42d5826305d20b840e481c1037216cc135830303da0bdc17782e705be071c0df81b7035e06a40cf819503160604150817702de059c0af8157029e051c14081410b6a092c1d2839d04b609041638275036a04dc16b827104be09b421985b1080208f22dac0010016002400a8003001e0e4c1ca839707320eb41f584b7047608fc122824f026204cc1378135027204f413e81430296054c0ad8163051e0a440ba8165053e05740bf8155031205340c98145033a09fc0d3813f059209cc12d83a1048116ce000800b001200540088393072a0e5c1cc83ad07d60fcc25b84b509c2137c11d823f048a093c098813304de04d409c813d04fa050c0a5815302b6058c2d28129079e) (ReplayFast.packedGroup 4 0x2002c00480150006003c003801307260e541cb8309084e10a41cc83ad07d612ec25c84b5047608fc122824f04c2099409885a7049a167c0dc81c103920b840eb82ef0b4208f41368271026e04ec09f827f028a05340aa815d02ca1694120839d04960a4414c82a3030606340cb81a1035616742cd84db04cd1696000800b00120054001800f000e004c0028393072a0e5c18283230612109c2148399075a0fac26484bb097212dc25a823b047e0914127826104ca04c402085a50b56169c1268297054206040c58195033e06a40d7859f037207040e482e103ae0bbc0f281eb0b5e0484110812b0b4208f41368271026e04ec09f827f028a05340aa815d02ca168c1a7827502820a040a3814f02ae057c0b3816f05320a8c0c1818d032e06840d5859d04ce16b412d8363090a0e941af826b04960c0c18081ed03f6079c28482f1069a07642d482e30396070a2d6c0010016002400a80070026109c21483eb099212ec25c84b5049e09841328041041207bc0f482f303b60b940e681c5037a169c12682cf059a06b40dd81a3038606640e5818f05c606140ec82a505e20a6c0f3829303da092c181848304d5168600883c70b41166e0008009002a000c0078007002600141828307084e10a425d84b9096e098413280410412)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_19 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_19).2 = 0x22000000000000201000002001000048101000090000001040000010002000260 := by rfl
theorem last_19 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x22000000000000201000002001000048101000090000001040000010002000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_19 ok_19
set_option maxRecDepth 65536 in
private def pr_20 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x649)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_20 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_20).2 = 0x2000000000002000220 := by rfl
theorem last_20 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000002000220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_20 ok_20
set_option maxRecDepth 65536 in
private def pr_21 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x484b30029)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_21 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_21).2 = 0x2000000000000000000000000000000020000000000000000000000000000000 := by rfl
theorem last_21 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000000000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_21 ok_21
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
private theorem unit_pin {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have b128 : plus l z d 128 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 128 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j12.mpr trivial)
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
  by_cases h_126 : (∃ i,(z i).2.val=61 ∧ (z i).1≠(z 0).1)
  ·
    have b126 : plus l z d 126 = true := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 126 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 61 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact eq.mpr (h_126)
    by_cases h_62 : (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1)
    ·
      have b62 : plus l z d 62 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 62 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 61 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_62)
      exact peel_all [125,253] _ (Reuse27.last_21 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b62,b126]) rfl
    ·
      have b62 : plus l z d 62 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 62 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 61 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_62) (eq.mp a))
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
          exact peel_all [5,9,25,73] _ (Reuse27.last_20 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl <;> simp [b2,b4,b12,b36]) rfl
        ·
          have b36 : plus l z d 36 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 36 = true ↔ (∃ i,(z i).2.val=35 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 35 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_36) (eq.mp a))
          exact peel_all [5,6,9,25,40,66,72,100,103,120,128,135,138,156,169,192,201,253,257] _ (Reuse27.last_19 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b20,b33,b36,b50,b51,b60,b64,b67,b69,b78,b84,b96,b100,b126,b128]) rfl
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
          exact peel_all [5,9,25,73] _ (Reuse27.last_18 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl <;> simp [b2,b4,b12,b36]) rfl
        ·
          have b36 : plus l z d 36 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 36 = true ↔ (∃ i,(z i).2.val=35 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 35 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_36) (eq.mp a))
          exact peel_all [5,9,25,40,66,72,100,103,120,124,128,135,138,156,169,192,200,253,257] _ (Reuse27.last_17 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b12,b20,b33,b36,b50,b51,b60,b62,b64,b67,b69,b78,b84,b96,b100,b126,b128]) rfl
  ·
    have b126 : plus l z d 126 = false := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 126 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 61 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact Bool.eq_false_iff.mpr (fun a => (h_126) (eq.mp a))
    by_cases h_62 : (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1)
    ·
      have b62 : plus l z d 62 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 62 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 61 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_62)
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
              exact peel_all [3,5,9,25,40,66,77,100,103,120,125,128,131,135,138,156,169,192,205,252,257] _ (Reuse27.last_16 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b4,b12,b20,b33,b38,b50,b51,b60,b62,b64,b65,b67,b69,b78,b84,b96,b102,b126,b128]) rfl
            ·
              have b1 : plus l z d 1 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 1 = true ↔ (∃ i,(z i).2.val=0 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 0 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_1) (eq.mp a))
              exact peel_all [2] _ (Reuse27.last_15 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl <;> simp [b1]) rfl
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
              exact peel_all [130] _ (Reuse27.last_14 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl <;> simp [b65]) rfl
            ·
              have b1 : plus l z d 1 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 1 = true ↔ (∃ i,(z i).2.val=0 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 0 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_1) (eq.mp a))
              exact peel_all [2] _ (Reuse27.last_13 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl <;> simp [b1]) rfl
        ·
          have b38 : plus l z d 38 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 38 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 37 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_38) (eq.mp a))
          exact peel_all [5,9,25,40,66,76,100,103,120,125,128,135,138,156,169,192,205,252,257] _ (Reuse27.last_12 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b12,b20,b33,b38,b50,b51,b60,b62,b64,b67,b69,b78,b84,b96,b102,b126,b128]) rfl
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
          exact peel_all [5,6,9,25,40,66,77,100,103,120,125,128,135,138,156,169,192,204,252,257] _ (Reuse27.last_11 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b20,b33,b38,b50,b51,b60,b62,b64,b67,b69,b78,b84,b96,b102,b126,b128]) rfl
        ·
          have b38 : plus l z d 38 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 38 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 37 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_38) (eq.mp a))
          exact peel_all [5,9,25,40,66,76,100,103,120,125,128,135,138,156,169,192,204,252,257] _ (Reuse27.last_10 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b12,b20,b33,b38,b50,b51,b60,b62,b64,b67,b69,b78,b84,b96,b102,b126,b128]) rfl
    ·
      have b62 : plus l z d 62 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 62 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 61 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_62) (eq.mp a))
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
              exact peel_all [31,159] _ (Reuse27.last_9 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b15,b79]) rfl
            ·
              have b15 : plus l z d 15 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 14 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_15) (eq.mp a))
              exact peel_all [5,6,9,25,30,40,47,66,100,103,120,124,128,135,138,156,159,169,175,192,252,257] _ (Reuse27.last_8 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b15,b20,b23,b33,b50,b51,b60,b62,b64,b67,b69,b78,b79,b84,b87,b96,b126,b128]) rfl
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
              exact peel_all [5,9,25,31,40,47,66,100,103,120,124,128,135,138,156,158,169,175,192,252] _ (Reuse27.last_7 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b12,b15,b20,b23,b33,b50,b51,b60,b62,b64,b67,b69,b78,b79,b84,b87,b96,b126]) rfl
            ·
              have b15 : plus l z d 15 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 14 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_15) (eq.mp a))
              exact peel_all [5,9,25,30,40,47,66,100,103,120,124,128,135,138,156,158,169,175,192,252,257] _ (Reuse27.last_6 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b12,b15,b20,b23,b33,b50,b51,b60,b62,b64,b67,b69,b78,b79,b84,b87,b96,b126,b128]) rfl
        ·
          have b23 : plus l z d 23 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 23 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 22 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_23) (eq.mp a))
          exact peel_all [5,9,25,40,46,66,100,103,120,124,128,135,138,156,169,175,192,252,257] _ (Reuse27.last_5 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b12,b20,b23,b33,b50,b51,b60,b62,b64,b67,b69,b78,b84,b87,b96,b126,b128]) rfl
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
              exact peel_all [5,9,17,25] _ (Reuse27.last_4 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl <;> simp [b2,b4,b8,b12]) rfl
            ·
              have b8 : plus l z d 8 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 7 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
              exact peel_all [5,9,16,25,40,47,66,100,103,120,124,128,135,138,145,156,169,174,192,252,257] _ (Reuse27.last_3 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b8,b12,b20,b23,b33,b50,b51,b60,b62,b64,b67,b69,b72,b78,b84,b87,b96,b126,b128]) rfl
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
              exact peel_all [5,9,17,25] _ (Reuse27.last_2 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl <;> simp [b2,b4,b8,b12]) rfl
            ·
              have b8 : plus l z d 8 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 7 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
              exact peel_all [5,16,25,47,66,100,103,120,124,128,135,138,144,156,174,192,252,257] _ (Reuse27.last_1 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b8,b12,b23,b33,b50,b51,b60,b62,b64,b67,b69,b72,b78,b87,b96,b126,b128]) rfl
        ·
          have b23 : plus l z d 23 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 23 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 22 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_23) (eq.mp a))
          exact peel_all [5,9,25,40,46,66,100,103,120,124,128,135,138,156,169,174,192,252,257] _ (Reuse27.last_0 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b12,b20,b23,b33,b50,b51,b60,b62,b64,b67,b69,b78,b84,b87,b96,b126,b128]) rfl
