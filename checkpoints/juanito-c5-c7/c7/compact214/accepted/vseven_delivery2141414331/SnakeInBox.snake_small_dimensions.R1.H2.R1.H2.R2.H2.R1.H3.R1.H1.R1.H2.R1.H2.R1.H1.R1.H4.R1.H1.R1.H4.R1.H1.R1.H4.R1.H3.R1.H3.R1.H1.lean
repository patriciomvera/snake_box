import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 99509627953203)) (leaf 57432909)) (.fork (.fork (leaf 4473315) (leaf 138003542139035)) (leaf 467537224469))) (.fork (.fork (.fork (leaf 4292895) (leaf 124802288115811)) (leaf 51407077454)) (.fork (.fork (leaf 54532587) (leaf 950815326183445870738781503552)) (leaf 66527500754985)))) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 109411004637315)) (leaf 40132468775)) (.fork (.fork (leaf 5014111) (leaf 140204578889967)) (leaf 35738356146207))) (.fork (.fork (.fork (leaf 4424137) (leaf 132505178595533)) (leaf 452503003883)) (.fork (.fork (leaf 55990941) (leaf 1129071441495734758279361364040)) (leaf 80823433846787))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel))⟩,(monoC true 26 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 24 49 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 38 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel))⟩,(carry (bothC h 18 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel))⟩,(incC true 14 28 5 (by decide +kernel))⟩,⟨⟨(monoC true 18 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 102814740275227)) (leaf 58219437)) (.fork (.fork (leaf 4506061) (leaf 139104933028021)) (leaf 475457037097))) (.fork (.fork (.fork (leaf 4407735) (leaf 129207851311203)) (leaf 437468783299)) (.fork (.fork (leaf 55401045) (leaf 1049828770395719859609753681960)) (leaf 70926889607261)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 119311441272983)) (leaf 44964896879)) (.fork (.fork (leaf 53762445) (leaf 817101480593356630685620125706)) (leaf 57729796874249))) (.fork (.fork (.fork (leaf 4456857) (leaf 136903761928345)) (leaf 461362455301)) (.fork (.fork (leaf 56548065) (leaf 1228113899115955198962762645616)) (leaf 95111044505643))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩,(monoC true 30 11 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(incC true 29 59 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,(incC true 4 8 3 (by decide +kernel))⟩,⟨⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bothC h 54 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,(incC true 20 41 5 (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 100616656707719)) (leaf 57826173)) (.fork (.fork (leaf 4489713) (leaf 138005018534011)) (leaf 472235418401))) (.fork (.fork (.fork (leaf 4334095) (leaf 124808731320451)) (leaf 53823291506)) (.fork (.fork (leaf 54893079) (leaf 990414902064831194602836918288)) (leaf 70926620958785)))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 114912724033677)) (leaf 42686259806)) (.fork (.fork (leaf 53188935) (leaf 747768374289135386171611070478)) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 4440501) (leaf 133606435217507)) (leaf 455724622579)) (.fork (.fork (leaf 56318661) (leaf 1178595087991454503742496538716)) (leaf 86322065793051))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel))⟩,(monoC true 28 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 3 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(incC true 16 32 7 (by decide +kernel))⟩,⟨⟨(monoC true 20 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 106114751766697)) (leaf 58384719)) (.fork (.fork (leaf 4530727) (leaf 140204444672183)) (leaf 26941189365801))) (.fork (.fork (.fork (leaf 4407807) (leaf 130307497500845)) (leaf 443777786579)) (.fork (.fork (leaf 55761537) (leaf 1084509830362490931464203714614)) (leaf 70927023808625)))) (.fork (.fork (.fork (.fork (leaf 4260175) (leaf 121509793800269)) (leaf 48051224604)) (.fork (.fork (leaf 54155709) (leaf 841863303177095435342177665044)) (leaf 62129454243881))) (.fork (.fork (.fork (leaf 4456953) (leaf 136905641205941)) (leaf 464449839883)) (.fork (.fork (leaf 57056031) (leaf 1252872095844639916863203786938)) (leaf 96218744414255))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,(endC h 38 true (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩,(incC true 8 16 6 (by decide +kernel))⟩,⟨⟨(monoC true 17 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel))⟩,(carry (missingC h 13 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 8 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 22 44 6 (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 99517413531813)) (leaf 57629541)) (.fork (.fork (leaf 4489627) (leaf 138004481728715)) (leaf 470624609051))) (.fork (.fork (.fork (leaf 4301323) (leaf 124806583574659)) (leaf 52615184480)) (.fork (.fork (leaf 54712833) (leaf 965653078595662189055595044870)) (leaf 69823216607263)))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 112711552868493)) (leaf 41877512257)) (.fork (.fork (leaf 5218911) (leaf 708149458509379421723259224078)) (leaf 44535120453641))) (.fork (.fork (.fork (leaf 4424189) (leaf 132507191861423)) (leaf 454113813233)) (.fork (.fork (leaf 56154801) (leaf 1143923699357457876775989264462)) (leaf 85221614641283))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,(monoC true 27 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel))⟩,(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 47 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,(incC true 15 31 6 (by decide +kernel))⟩,⟨⟨(monoC true 19 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 105015105904687)) (leaf 58384685)) (.fork (.fork (leaf 4522397) (leaf 139105067163771)) (leaf 478275953455))) (.fork (.fork (.fork (leaf 4407779) (leaf 130303739076653)) (leaf 440690401997)) (.fork (.fork (leaf 55581291) (leaf 1059748007188411278803332268172)) (leaf 70927023743041)))) (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 120407060602907)) (leaf 46574649350)) (.fork (.fork (leaf 53959077) (leaf 827006209981051255601953816590)) (leaf 61029808365607))) (.fork (.fork (.fork (leaf 4456911) (leaf 136904835899593)) (leaf 462973264647)) (.fork (.fork (leaf 56875785) (leaf 1242968575382764907675556429942)) (leaf 95119232770093))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨⟨(monoC true 16 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,(incC true 21 42 6 (by decide +kernel))⟩,⟨⟨(monoC true 23 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 101716973625397)) (leaf 58022805)) (.fork (.fork (leaf 4506025) (leaf 139100905971885)) (leaf 473846227747))) (.fork (.fork (.fork (leaf 4407703) (leaf 125909316427875)) (leaf 434381398715)) (.fork (.fork (leaf 55073325) (leaf 1010224360840220446634527490072)) (leaf 70926889525345)))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 118209782161559)) (leaf 43354087511)) (.fork (.fork (leaf 53565813) (leaf 767577834835439091427274178582)) (leaf 56628540203047))) (.fork (.fork (.fork (leaf 4440565) (leaf 134705544077493)) (leaf 457335431929)) (.fork (.fork (leaf 56482521) (leaf 1198399711211152762293703704676)) (leaf 89619258433539))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel))⟩,(monoC true 29 10 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩,(incC true 2 4 2 (by decide +kernel))⟩,⟨⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,(incC true 17 35 8 (by decide +kernel))⟩,⟨⟨(monoC true 21 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 107211444477955)) (leaf 58399683)) (.fork (.fork (leaf 4555261) (leaf 140204578791547)) (leaf 35737416622125))) (.fork (.fork (.fork (leaf 4424105) (leaf 132503030833321)) (leaf 450892194535)) (.fork (.fork (leaf 55827081) (leaf 1109271653573455062324326170688)) (leaf 72019286728707)))) (.fork (.fork (.fork (.fork (leaf 4276563) (leaf 121510062301381)) (leaf 50064736314)) (.fork (.fork (leaf 54352341) (leaf 871577491081897872010833952800)) (leaf 65427854778423))) (.fork (.fork (.fork (leaf 4473257) (leaf 138001260044443)) (leaf 465926415121)) (.fork (leaf 57236277) (leaf 97318390292525))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩,(monoC true 31 11 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel))⟩,(incC true 13 26 4 (by decide +kernel))⟩,⟨⟨(monoC true 17 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩,(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 23 47 6 (by decide +kernel))⟩,⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 99516339658901)) (leaf 57465681)) (.fork (.fork (leaf 4473337) (leaf 138004481663099)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 4292929) (leaf 124805778268291)) (leaf 51944013910)) (.fork (.fork (leaf 54680061) (leaf 950815326183454880137596502080)) (leaf 66528305913909)))) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 111610833232003)) (leaf 40669405231)) (.fork (.fork (leaf 5021876) (leaf 653673446877058986333161201670)) (leaf 40134925950981))) (.fork (.fork (.fork (leaf 4424177) (leaf 132506789388489)) (leaf 452771472107)) (.fork (.fork (leaf 56122029) (leaf 1138976170883411369896696709196)) (leaf 85214231765019))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel))⟩,(monoC true 26 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 32, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 25 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩,⟨⟨(monoC true 19 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 633) (leaf 103915996946589)) (leaf 58384671)) (.fork (.fork (leaf 4522393) (leaf 139105066770555)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 4407759) (leaf 129207986053219)) (leaf 440421933773)) (.fork (.fork (leaf 55433817) (leaf 1049843277800734667185862017064)) (leaf 70926889607285)))) (.fork (.fork (.fork (.fork (leaf 4243795) (leaf 120406926254107)) (leaf 45501833335)) (.fork (.fork (leaf 53926305) (leaf 827006209980988204657079271438)) (leaf 57731273482311))) (.fork (.fork (.fork (leaf 4456895) (leaf 136903762043033)) (leaf 461630923525)) (.fork (.fork (leaf 56711925) (leaf 1228113899115955198964373520496)) (leaf 95118829920301))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel))⟩,(endC h 14 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩,(incC true 6 13 3 (by decide +kernel))⟩,⟨⟨(monoC true 15 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel))⟩,(incC true 20 41 7 (by decide +kernel))⟩,⟨⟨(monoC true 22 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 101716972740661)) (leaf 57990033)) (.fork (.fork (leaf 4497955) (leaf 138005152948451)) (leaf 473577759523))) (.fork (.fork (.fork (leaf 4407687) (leaf 125907840344261)) (leaf 54494462076)) (.fork (.fork (leaf 55040553) (leaf 1005271996146404660473263865878)) (leaf 70926889394241)))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 114912858316945)) (leaf 42951385169)) (.fork (.fork (leaf 53385567) (leaf 747768376060085868192602570766)) (leaf 53332690001951))) (.fork (.fork (.fork (leaf 4440541) (leaf 134702322458677)) (leaf 457066963705)) (.fork (.fork (leaf 56351433) (leaf 1183547452611514839356069363806)) (leaf 87421576536091))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩,(monoC true 29 8 (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 28 56 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 13 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 4 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(monoC true 20 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 106115288703129)) (leaf 58384727)) (.fork (.fork (leaf 4538781) (leaf 140204578398331)) (leaf 31339772813353))) (.fork (.fork (.fork (leaf 4424089) (leaf 131404458745903)) (leaf 445120127705)) (.fork (.fork (leaf 55794309) (leaf 1104319288916514748262167855166)) (leaf 70927023825015)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 121509793849421)) (leaf 48856629288)) (.fork (.fork (leaf 54319569) (leaf 846815668756404478836625424406)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4473219) (leaf 136905775554777)) (leaf 464718308107)) (.fork (.fork (leaf 57088803) (leaf 1262776220732490710621275799678)) (leaf 97318390243373))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(incC true 9 19 5 (by decide +kernel))⟩,⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,(carry (missingC h 19 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(monoC true 24 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 99517816152117)) (leaf 57662313)) (.fork (.fork (leaf 4489645) (leaf 138004750229731)) (leaf 470893077275))) (.fork (.fork (.fork (leaf 4309327) (leaf 124807926014083)) (leaf 53286355050)) (.fork (.fork (leaf 54860307) (leaf 990405230067978467210733617168)) (leaf 70926084087873)))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 113809185431687)) (leaf 42548682827)) (.fork (.fork (leaf 53002939) (leaf 742796666782183246296282071052)) (leaf 52232641437727))) (.fork (.fork (.fork (leaf 4440477) (leaf 133605898084451)) (leaf 455456154355)) (.fork (.fork (leaf 56187573) (leaf 1143928535577249675705230409806)) (leaf 85222151577731))))) :=
  ⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(monoC true 27 10 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 26 52 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel))⟩,(carry (bothC h 36 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 2 4 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 643) (leaf 106113677893785)) (leaf 58384695)) (.fork (.fork (leaf 4522489) (leaf 140200686117039)) (leaf 7147429601283))) (.fork (.fork (.fork (leaf 4407799) (leaf 130306155323469)) (leaf 443509318355)) (.fork (.fork (leaf 55614063) (leaf 1079557465668652625655670014100)) (leaf 70927023808577)))) (.fork (.fork (.fork (.fork (leaf 4260127) (leaf 121506572230805)) (leaf 47245819920)) (.fork (.fork (leaf 54122937) (leaf 836910939368709852820780105746)) (leaf 62125695688749))) (.fork (.fork (.fork (leaf 4456943) (leaf 136905372803273)) (leaf 463241732871)) (.fork (.fork (leaf 56908557) (leaf 1247920940039705221736103870584)) (leaf 96218475782191))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 8 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 101717107974297)) (leaf 58186665)) (.fork (.fork (leaf 4506029) (leaf 139104127393965)) (leaf 475188568873))) (.fork (.fork (.fork (leaf 4407723) (leaf 127008827564131)) (leaf 435992208065)) (.fork (.fork (leaf 55237185) (leaf 1015176725534081272640691126410)) (leaf 70926889590881)))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 119307817394325)) (leaf 43756789853)) (.fork (.fork (leaf 53598585) (leaf 812149115899509319876720771140)) (leaf 56630687899719))) (.fork (.fork (.fork (leaf 4440573) (leaf 135804250415303)) (leaf 460154348287)) (.fork (.fork (leaf 56515293) (leaf 1223161534459014884902751813742)) (leaf 89620063739907))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,(incC true 29 59 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(incC true 3 7 3 (by decide +kernel))⟩,⟨⟨(monoC true 14 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel))⟩,(carry (bothC h 45 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(incC true 19 38 7 (by decide +kernel))⟩,⟨⟨(monoC true 21 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 681) (leaf 107212249784323)) (leaf 38521659407)) (.fork (.fork (leaf 4972718) (leaf 140204578857083)) (leaf 35737953558581))) (.fork (.fork (.fork (leaf 4424117) (leaf 132505178579089)) (leaf 451160662759)) (.fork (.fork (leaf 55958169) (leaf 1129066605497276867736515969096)) (leaf 76425118900227)))) (.fork (.fork (.fork (.fork (leaf 4276567) (leaf 124801482793059)) (leaf 50601672770)) (.fork (.fork (leaf 54499815) (leaf 911196408632676376074215096368)) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 4473289) (leaf 138001528610971)) (leaf 466194883345)) (.fork (leaf 57269049) (leaf 97318524526761))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,(incC true 13 26 6 (by decide +kernel))⟩,⟨⟨(monoC true 18 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 23 47 8 (by decide +kernel))⟩,⟨(monoC true 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 99513654517813)) (leaf 57449295)) (.fork (.fork (leaf 4473317) (leaf 138004481400955)) (leaf 467671458581))) (.fork (.fork (.fork (leaf 4292909) (leaf 124805644050563)) (leaf 51809779796)) (.fork (.fork (leaf 54663675) (leaf 950815326183454880137596371008)) (leaf 66527500755017)))) (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 109411541508227)) (leaf 40266702889)) (.fork (.fork (leaf 5021748) (leaf 140204713140347)) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 4424165) (leaf 132506789388457)) (leaf 452637237995)) (.fork (.fork (leaf 56007327) (leaf 1138976170883397857448144502860)) (leaf 83022725570691))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 41 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 48, 32, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 25 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩,(incC true 14 28 6 (by decide +kernel))⟩,⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 625) (leaf 102814874558491)) (leaf 58383297)) (.fork (.fork (leaf 4506097) (leaf 139105066262651)) (leaf 476665144109))) (.fork (.fork (.fork (leaf 4407743) (leaf 129207851573347)) (leaf 437603017411)) (.fork (.fork (leaf 55417431) (leaf 1049843277800703140339202981928)) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 4243787) (leaf 119311441764505)) (leaf 45099130993)) (.fork (.fork (leaf 53778831) (leaf 822024830477183337389646970892)) (leaf 57731273482279))) (.fork (.fork (.fork (leaf 4456873) (leaf 136903762026649)) (leaf 461496689413)) (.fork (.fork (leaf 56695539) (leaf 1228113899115955198964373258352)) (leaf 95115071037483))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(monoC true 15 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel))⟩,(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩,(incC true 20 41 6 (by decide +kernel))⟩,⟨⟨(monoC true 22 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 100617059377319)) (leaf 57842559)) (.fork (.fork (leaf 4489725) (leaf 138005018599603)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 4407683) (leaf 125906229502117)) (leaf 54225993848)) (.fork (.fork (leaf 55024167) (leaf 990414902064898750246514917392)) (leaf 70926621089889)))) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 114912724066449)) (leaf 42817151055)) (.fork (.fork (leaf 53205321) (leaf 747768376060085867642511212558)) (leaf 53332689936415))) (.fork (.fork (.fork (leaf 4440525) (leaf 134702322065461)) (leaf 455858856691)) (.fork (.fork (leaf 56335047) (leaf 1183538385630951721292142985310)) (leaf 86322065858587))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩,(monoC true 28 10 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (missingC h 59 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 13 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,(carry (bothC h 38 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,(incC true 16 32 8 (by decide +kernel))⟩,⟨⟨(monoC true 20 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 106114751783085)) (leaf 58384725)) (.fork (.fork (leaf 4538769) (leaf 140204577906811)) (leaf 29140078338053))) (.fork (.fork (.fork (leaf 4424081) (leaf 131403384971311)) (leaf 444985893593)) (.fork (.fork (leaf 55777923) (leaf 1104319288879598739917588643902)) (leaf 70927023824991)))) (.fork (.fork (.fork (.fork (leaf 4260193) (leaf 121509793800333)) (leaf 48453926946)) (.fork (.fork (leaf 54303183) (leaf 841863304062557166928214392852)) (leaf 62129454243913))) (.fork (.fork (.fork (leaf 4465183) (leaf 136905775456473)) (leaf 464584073995)) (.fork (.fork (leaf 57072417) (leaf 1257824460501553204927940493436)) (leaf 97318389293101))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,(endC h 41 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,(incC true 9 19 4 (by decide +kernel))⟩,⟨⟨(monoC true 17 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 70] (by decide)) (by decide +kernel))⟩,(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel))⟩,(incC true 22 44 7 (by decide +kernel))⟩,⟨⟨(monoC true 24 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 99517815234611)) (leaf 57645927)) (.fork (.fork (leaf 4489643) (leaf 138004616012003)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 4309295) (leaf 124807791796355)) (leaf 52883652708)) (.fork (.fork (leaf 54843921) (leaf 985462537371051437238592258062)) (leaf 69826438291503)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 112711552966797)) (leaf 42414448713)) (.fork (.fork (leaf 52822711) (leaf 732911281978543932467369525284)) (leaf 48933703852041))) (.fork (.fork (.fork (leaf 4432411) (leaf 133605897822307)) (leaf 454248047345)) (.fork (.fork (leaf 56171187) (leaf 1143928535577245169356555534414)) (leaf 85221748859011))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 1 2 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨⟨(monoC true 19 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 106113677861009)) (leaf 58384687)) (.fork (.fork (leaf 4522433) (leaf 139105067229307)) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4407791) (leaf 130304007577645)) (leaf 443375084243)) (.fork (.fork (leaf 55597677) (leaf 1074605100974805312646807699506)) (leaf 70927023743073)))) (.fork (.fork (.fork (.fork (leaf 4260105) (leaf 120409073868827)) (leaf 46843117578)) (.fork (.fork (leaf 53975463) (leaf 831958574674831012416107118608)) (leaf 61029808365639))) (.fork (.fork (.fork (leaf 4456927) (leaf 136905372803241)) (leaf 463107498759)) (.fork (.fork (leaf 56892171) (leaf 1247920940039696207939779362936)) (leaf 96216999387271))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel))⟩,(endC h 22 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,(incC true 8 16 3 (by decide +kernel))⟩,⟨⟨(monoC true 16 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 56, 8, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel))⟩,(incC true 21 42 7 (by decide +kernel))⟩,⟨⟨(monoC true 23 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 101716973658265)) (leaf 58039191)) (.fork (.fork (leaf 4506027) (leaf 139103053652125)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 4407707) (leaf 125909316690019)) (leaf 435857973953)) (.fork (.fork (leaf 55220799) (leaf 1010224360840251973481186525208)) (leaf 70926889590849)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 119307280507029)) (leaf 43488321625)) (.fork (.fork (leaf 53582199) (leaf 792339655980340863884071403552)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 4440571) (leaf 134705812644067)) (leaf 460020114175)) (.fork (.fork (leaf 56498907) (leaf 1223161534422098876556561989742)) (leaf 89619526868995))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,(monoC true 29 11 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,(incC true 19 38 6 (by decide +kernel))⟩,⟨⟨(monoC true 21 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 107211712913411)) (leaf 38118957065)) (.fork (.fork (leaf 4563499) (leaf 140204578824383)) (leaf 35737953542185))) (.fork (.fork (.fork (leaf 4424109) (leaf 132504104607917)) (leaf 451026428647)) (.fork (.fork (leaf 55941783) (leaf 1109271653573455062324326301760)) (leaf 72020360470531)))) (.fork (.fork (.fork (.fork (leaf 4276565) (leaf 121510330736797)) (leaf 50467438656)) (.fork (.fork (leaf 54483429) (leaf 886434585716887172541300916262)) (leaf 65427989127267))) (.fork (.fork (.fork (leaf 4473269) (leaf 138001394393243)) (leaf 466060649233)) (.fork (leaf 57252663) (leaf 97318524526737))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bothC h 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(incC true 13 26 5 (by decide +kernel))⟩,⟨⟨(monoC true 18 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 23 47 7 (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 99516876496949)) (leaf 57613155)) (.fork (.fork (leaf 4489617) (leaf 138004481728683)) (leaf 470490374939))) (.fork (.fork (.fork (leaf 4292987) (leaf 124806046703747)) (leaf 52212482138)) (.fork (.fork (leaf 54696447) (leaf 955748349207967563039883952259)) (leaf 68723570810925)))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 112706183635021)) (leaf 41206341687)) (.fork (.fork (leaf 5218380) (leaf 688339999733990169691568619526)) (leaf 43433863667727))) (.fork (.fork (.fork (leaf 4424185) (leaf 132507057627309)) (leaf 453979579121)) (.fork (.fork (leaf 56138415) (leaf 1138976170883411369896697168012)) (leaf 85218258313243))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel))⟩,(monoC true 27 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,(incC true 26 52 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 44 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (bothC h 26 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,(incC true 15 31 5 (by decide +kernel))⟩,⟨⟨(monoC true 19 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 105015105675311)) (leaf 58384681)) (.fork (.fork (leaf 4522395) (leaf 139105067032699)) (leaf 476933612333))) (.fork (.fork (.fork (leaf 4407775) (leaf 130303738880045)) (leaf 440556167885)) (.fork (.fork (leaf 55450203) (leaf 1054795642494563965795006758954)) (leaf 70927023611969)))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 120406926319643)) (leaf 45636067449)) (.fork (.fork (leaf 53942691) (leaf 827006209981051255051862458382)) (leaf 61029808201775))) (.fork (.fork (.fork (leaf 4456897) (leaf 136904835899561)) (leaf 461765157637)) (.fork (.fork (leaf 56728311) (leaf 1238016210762704572061983604852)) (leaf 95119231787051))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,(endC h 19 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 30 61 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩,(incC true 6 13 4 (by decide +kernel))⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bothC h 59 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨⟨(monoC true 22 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 101716973494325)) (leaf 58006419)) (.fork (.fork (leaf 4506001) (leaf 138005287166179)) (leaf 473711993635))) (.fork (.fork (.fork (leaf 4407695) (leaf 125908377247941)) (leaf 54628696190)) (.fork (.fork (leaf 55056939) (leaf 1010214688548219814063071363096)) (leaf 70926889525313)))) (.fork (.fork (.fork (.fork (leaf 4227409) (leaf 118207768879239)) (leaf 43085619283)) (.fork (.fork (leaf 53401953) (leaf 747768376060085868192602603534)) (leaf 56628003282983))) (.fork (.fork (.fork (leaf 4440549) (leaf 134702591025205)) (leaf 457201197817)) (.fork (.fork (leaf 56367819) (leaf 1193447346517305449837751713954)) (leaf 88521223381137))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 28 56 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 13 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 4 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩,(incC true 17 35 7 (by decide +kernel))⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 106115557138605)) (leaf 58384753)) (.fork (.fork (leaf 4555249) (leaf 140204578660475)) (leaf 34638307647519))) (.fork (.fork (.fork (leaf 4424093) (leaf 132503030833297)) (leaf 445254361817)) (.fork (.fork (leaf 55810695) (leaf 1109271653573446052925511303232)) (leaf 72018749857795)))) (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 121510062301261)) (leaf 49796268086)) (.fork (.fork (leaf 54335955) (leaf 846815668756404478836625522710)) (leaf 62129856897071))) (.fork (.fork (.fork (leaf 4473241) (leaf 137997233135739)) (leaf 464852542219)) (.fork (leaf 57105189) (leaf 97318390276241))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(endC h 55 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨⟨(monoC true 17 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(incC true 22 44 9 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 100615582834823)) (leaf 57809787)) (.fork (.fork (leaf 4489665) (leaf 138005018271867)) (leaf 472101184289))) (.fork (.fork (.fork (leaf 4325663) (leaf 124808194449539)) (leaf 53689057392)) (.fork (.fork (leaf 54876693) (leaf 990414901474535384244131266576)) (leaf 70926084087889)))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 114912723574861)) (leaf 42682916941)) (.fork (.fork (leaf 53008689) (leaf 747749031476021552104815771662)) (leaf 53331750395977))) (.fork (.fork (.fork (leaf 4440493) (leaf 133606032564323)) (leaf 455590388467)) (.fork (.fork (leaf 56302275) (leaf 1168690358751333830316596461656)) (leaf 85222285795459))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,(monoC true 28 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 27 55 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bothC h 37 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨⟨(monoC true 20 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 647) (leaf 106114751766673)) (leaf 58384705)) (.fork (.fork (leaf 4522493) (leaf 140203907735727)) (leaf 11545476112387))) (.fork (.fork (.fork (leaf 4407803) (leaf 130306960662733)) (leaf 443643552467)) (.fork (.fork (leaf 55630449) (leaf 1084509830362490931463398277174)) (leaf 70927023808609)))) (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 121506840682651)) (leaf 47380054034)) (.fork (.fork (leaf 54139323) (leaf 836910939368709853920291733522)) (leaf 62127843418185))) (.fork (.fork (.fork (leaf 4456945) (leaf 136905372803301)) (leaf 464315605771)) (.fork (.fork (leaf 56924943) (leaf 1247920940039705221737177612408)) (leaf 96218744217647))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,(endC h 31 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel))⟩,(incC true 8 16 5 (by decide +kernel))⟩,⟨⟨(monoC true 16 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩,(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨⟨(monoC true 23 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 601) (leaf 102814740209691)) (leaf 58203051)) (.fork (.fork (leaf 4506057) (leaf 139104664461493)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4407731) (leaf 128108474212521)) (leaf 437334549187)) (.fork (.fork (leaf 55253571) (leaf 1020129090227928585098253926428)) (leaf 70926889590897)))) (.fork (.fork (.fork (.fork (leaf 4227457) (leaf 119309428007063)) (leaf 44562194537)) (.fork (.fork (leaf 53746059) (leaf 817101480593356629586108497930)) (leaf 56631493189671))) (.fork (.fork (.fork (leaf 4456849) (leaf 136901614280857)) (leaf 460288582399)) (.fork (.fork (leaf 56531679) (leaf 1228113899115946189564484649072)) (leaf 94018647187587))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩,(monoC true 30 10 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩,(incC true 4 8 2 (by decide +kernel))⟩,⟨⟨(monoC true 14 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,(carry (bothC h 51 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩,⟨⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 107213323526147)) (leaf 39058595863)) (.fork (.fork (leaf 5014110) (leaf 140204578889919)) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4424129) (leaf 132505178579145)) (leaf 452368769771)) (.fork (.fork (leaf 55974555) (leaf 1129071441200555326253214793800)) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 4276583) (leaf 124801751244899)) (leaf 51004375112)) (.fork (.fork (leaf 54516201) (leaf 935920755438411884356153589818)) (leaf 66524816023605))) (.fork (.fork (.fork (leaf 4473305) (leaf 138003407790235)) (leaf 466329117457)) (.fork (leaf 57285435) (leaf 98416693764227))))) :=
  ⟨⟨⟨⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨⟨(monoC true 18 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 35 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 23 47 9 (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 99509627953203)) (leaf 57432909)) (.fork (.fork (leaf 4473315) (leaf 138003542139035)) (leaf 467537224469))) (.fork (.fork (.fork (leaf 4292895) (leaf 124802288115811)) (leaf 51407077454)) (.fork (.fork (leaf 54532587) (leaf 950815326183445870738781503552)) (leaf 66527500754985)))) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 109411004637315)) (leaf 40132468775)) (.fork (.fork (leaf 5014111) (leaf 140204578889967)) (leaf 35738356146207))) (.fork (.fork (.fork (leaf 4424137) (leaf 132505178595533)) (leaf 452503003883)) (.fork (.fork (leaf 55990941) (leaf 1129071441495734758279361364040)) (leaf 80823433846787))))) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 102814740275227)) (leaf 58219437)) (.fork (.fork (leaf 4506061) (leaf 139104933028021)) (leaf 475457037097))) (.fork (.fork (.fork (leaf 4407735) (leaf 129207851311203)) (leaf 437468783299)) (.fork (.fork (leaf 55401045) (leaf 1049828770395719859609753681960)) (leaf 70926889607261)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 119311441272983)) (leaf 44964896879)) (.fork (.fork (leaf 53762445) (leaf 817101480593356630685620125706)) (leaf 57729796874249))) (.fork (.fork (.fork (leaf 4456857) (leaf 136903761928345)) (leaf 461362455301)) (.fork (.fork (leaf 56548065) (leaf 1228113899115955198962762645616)) (leaf 95111044505643)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 100616656707719)) (leaf 57826173)) (.fork (.fork (leaf 4489713) (leaf 138005018534011)) (leaf 472235418401))) (.fork (.fork (.fork (leaf 4334095) (leaf 124808731320451)) (leaf 53823291506)) (.fork (.fork (leaf 54893079) (leaf 990414902064831194602836918288)) (leaf 70926620958785)))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 114912724033677)) (leaf 42686259806)) (.fork (.fork (leaf 53188935) (leaf 747768374289135386171611070478)) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 4440501) (leaf 133606435217507)) (leaf 455724622579)) (.fork (.fork (leaf 56318661) (leaf 1178595087991454503742496538716)) (leaf 86322065793051))))) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 106114751766697)) (leaf 58384719)) (.fork (.fork (leaf 4530727) (leaf 140204444672183)) (leaf 26941189365801))) (.fork (.fork (.fork (leaf 4407807) (leaf 130307497500845)) (leaf 443777786579)) (.fork (.fork (leaf 55761537) (leaf 1084509830362490931464203714614)) (leaf 70927023808625)))) (.fork (.fork (.fork (.fork (leaf 4260175) (leaf 121509793800269)) (leaf 48051224604)) (.fork (.fork (leaf 54155709) (leaf 841863303177095435342177665044)) (leaf 62129454243881))) (.fork (.fork (.fork (leaf 4456953) (leaf 136905641205941)) (leaf 464449839883)) (.fork (.fork (leaf 57056031) (leaf 1252872095844639916863203786938)) (leaf 96218744414255))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 99517413531813)) (leaf 57629541)) (.fork (.fork (leaf 4489627) (leaf 138004481728715)) (leaf 470624609051))) (.fork (.fork (.fork (leaf 4301323) (leaf 124806583574659)) (leaf 52615184480)) (.fork (.fork (leaf 54712833) (leaf 965653078595662189055595044870)) (leaf 69823216607263)))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 112711552868493)) (leaf 41877512257)) (.fork (.fork (leaf 5218911) (leaf 708149458509379421723259224078)) (leaf 44535120453641))) (.fork (.fork (.fork (leaf 4424189) (leaf 132507191861423)) (leaf 454113813233)) (.fork (.fork (leaf 56154801) (leaf 1143923699357457876775989264462)) (leaf 85221614641283))))) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 105015105904687)) (leaf 58384685)) (.fork (.fork (leaf 4522397) (leaf 139105067163771)) (leaf 478275953455))) (.fork (.fork (.fork (leaf 4407779) (leaf 130303739076653)) (leaf 440690401997)) (.fork (.fork (leaf 55581291) (leaf 1059748007188411278803332268172)) (leaf 70927023743041)))) (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 120407060602907)) (leaf 46574649350)) (.fork (.fork (leaf 53959077) (leaf 827006209981051255601953816590)) (leaf 61029808365607))) (.fork (.fork (.fork (leaf 4456911) (leaf 136904835899593)) (leaf 462973264647)) (.fork (.fork (leaf 56875785) (leaf 1242968575382764907675556429942)) (leaf 95119232770093)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 101716973625397)) (leaf 58022805)) (.fork (.fork (leaf 4506025) (leaf 139100905971885)) (leaf 473846227747))) (.fork (.fork (.fork (leaf 4407703) (leaf 125909316427875)) (leaf 434381398715)) (.fork (.fork (leaf 55073325) (leaf 1010224360840220446634527490072)) (leaf 70926889525345)))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 118209782161559)) (leaf 43354087511)) (.fork (.fork (leaf 53565813) (leaf 767577834835439091427274178582)) (leaf 56628540203047))) (.fork (.fork (.fork (leaf 4440565) (leaf 134705544077493)) (leaf 457335431929)) (.fork (.fork (leaf 56482521) (leaf 1198399711211152762293703704676)) (leaf 89619258433539))))) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 107211444477955)) (leaf 58399683)) (.fork (.fork (leaf 4555261) (leaf 140204578791547)) (leaf 35737416622125))) (.fork (.fork (.fork (leaf 4424105) (leaf 132503030833321)) (leaf 450892194535)) (.fork (.fork (leaf 55827081) (leaf 1109271653573455062324326170688)) (leaf 72019286728707)))) (.fork (.fork (.fork (.fork (leaf 4276563) (leaf 121510062301381)) (leaf 50064736314)) (.fork (.fork (leaf 54352341) (leaf 871577491081897872010833952800)) (leaf 65427854778423))) (.fork (.fork (.fork (leaf 4473257) (leaf 138001260044443)) (leaf 465926415121)) (.fork (leaf 57236277) (leaf 97318390292525)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 99516339658901)) (leaf 57465681)) (.fork (.fork (leaf 4473337) (leaf 138004481663099)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 4292929) (leaf 124805778268291)) (leaf 51944013910)) (.fork (.fork (leaf 54680061) (leaf 950815326183454880137596502080)) (leaf 66528305913909)))) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 111610833232003)) (leaf 40669405231)) (.fork (.fork (leaf 5021876) (leaf 653673446877058986333161201670)) (leaf 40134925950981))) (.fork (.fork (.fork (leaf 4424177) (leaf 132506789388489)) (leaf 452771472107)) (.fork (.fork (leaf 56122029) (leaf 1138976170883411369896696709196)) (leaf 85214231765019))))) (.fork (.fork (.fork (.fork (.fork (leaf 633) (leaf 103915996946589)) (leaf 58384671)) (.fork (.fork (leaf 4522393) (leaf 139105066770555)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 4407759) (leaf 129207986053219)) (leaf 440421933773)) (.fork (.fork (leaf 55433817) (leaf 1049843277800734667185862017064)) (leaf 70926889607285)))) (.fork (.fork (.fork (.fork (leaf 4243795) (leaf 120406926254107)) (leaf 45501833335)) (.fork (.fork (leaf 53926305) (leaf 827006209980988204657079271438)) (leaf 57731273482311))) (.fork (.fork (.fork (leaf 4456895) (leaf 136903762043033)) (leaf 461630923525)) (.fork (.fork (leaf 56711925) (leaf 1228113899115955198964373520496)) (leaf 95118829920301)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 101716972740661)) (leaf 57990033)) (.fork (.fork (leaf 4497955) (leaf 138005152948451)) (leaf 473577759523))) (.fork (.fork (.fork (leaf 4407687) (leaf 125907840344261)) (leaf 54494462076)) (.fork (.fork (leaf 55040553) (leaf 1005271996146404660473263865878)) (leaf 70926889394241)))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 114912858316945)) (leaf 42951385169)) (.fork (.fork (leaf 53385567) (leaf 747768376060085868192602570766)) (leaf 53332690001951))) (.fork (.fork (.fork (leaf 4440541) (leaf 134702322458677)) (leaf 457066963705)) (.fork (.fork (leaf 56351433) (leaf 1183547452611514839356069363806)) (leaf 87421576536091))))) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 106115288703129)) (leaf 58384727)) (.fork (.fork (leaf 4538781) (leaf 140204578398331)) (leaf 31339772813353))) (.fork (.fork (.fork (leaf 4424089) (leaf 131404458745903)) (leaf 445120127705)) (.fork (.fork (leaf 55794309) (leaf 1104319288916514748262167855166)) (leaf 70927023825015)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 121509793849421)) (leaf 48856629288)) (.fork (.fork (leaf 54319569) (leaf 846815668756404478836625424406)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4473219) (leaf 136905775554777)) (leaf 464718308107)) (.fork (.fork (leaf 57088803) (leaf 1262776220732490710621275799678)) (leaf 97318390243373))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 99517816152117)) (leaf 57662313)) (.fork (.fork (leaf 4489645) (leaf 138004750229731)) (leaf 470893077275))) (.fork (.fork (.fork (leaf 4309327) (leaf 124807926014083)) (leaf 53286355050)) (.fork (.fork (leaf 54860307) (leaf 990405230067978467210733617168)) (leaf 70926084087873)))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 113809185431687)) (leaf 42548682827)) (.fork (.fork (leaf 53002939) (leaf 742796666782183246296282071052)) (leaf 52232641437727))) (.fork (.fork (.fork (leaf 4440477) (leaf 133605898084451)) (leaf 455456154355)) (.fork (.fork (leaf 56187573) (leaf 1143928535577249675705230409806)) (leaf 85222151577731))))) (.fork (.fork (.fork (.fork (.fork (leaf 643) (leaf 106113677893785)) (leaf 58384695)) (.fork (.fork (leaf 4522489) (leaf 140200686117039)) (leaf 7147429601283))) (.fork (.fork (.fork (leaf 4407799) (leaf 130306155323469)) (leaf 443509318355)) (.fork (.fork (leaf 55614063) (leaf 1079557465668652625655670014100)) (leaf 70927023808577)))) (.fork (.fork (.fork (.fork (leaf 4260127) (leaf 121506572230805)) (leaf 47245819920)) (.fork (.fork (leaf 54122937) (leaf 836910939368709852820780105746)) (leaf 62125695688749))) (.fork (.fork (.fork (leaf 4456943) (leaf 136905372803273)) (leaf 463241732871)) (.fork (.fork (leaf 56908557) (leaf 1247920940039705221736103870584)) (leaf 96218475782191)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 101717107974297)) (leaf 58186665)) (.fork (.fork (leaf 4506029) (leaf 139104127393965)) (leaf 475188568873))) (.fork (.fork (.fork (leaf 4407723) (leaf 127008827564131)) (leaf 435992208065)) (.fork (.fork (leaf 55237185) (leaf 1015176725534081272640691126410)) (leaf 70926889590881)))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 119307817394325)) (leaf 43756789853)) (.fork (.fork (leaf 53598585) (leaf 812149115899509319876720771140)) (leaf 56630687899719))) (.fork (.fork (.fork (leaf 4440573) (leaf 135804250415303)) (leaf 460154348287)) (.fork (.fork (leaf 56515293) (leaf 1223161534459014884902751813742)) (leaf 89620063739907))))) (.fork (.fork (.fork (.fork (.fork (leaf 681) (leaf 107212249784323)) (leaf 38521659407)) (.fork (.fork (leaf 4972718) (leaf 140204578857083)) (leaf 35737953558581))) (.fork (.fork (.fork (leaf 4424117) (leaf 132505178579089)) (leaf 451160662759)) (.fork (.fork (leaf 55958169) (leaf 1129066605497276867736515969096)) (leaf 76425118900227)))) (.fork (.fork (.fork (.fork (leaf 4276567) (leaf 124801482793059)) (leaf 50601672770)) (.fork (.fork (leaf 54499815) (leaf 911196408632676376074215096368)) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 4473289) (leaf 138001528610971)) (leaf 466194883345)) (.fork (leaf 57269049) (leaf 97318524526761))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 99513654517813)) (leaf 57449295)) (.fork (.fork (leaf 4473317) (leaf 138004481400955)) (leaf 467671458581))) (.fork (.fork (.fork (leaf 4292909) (leaf 124805644050563)) (leaf 51809779796)) (.fork (.fork (leaf 54663675) (leaf 950815326183454880137596371008)) (leaf 66527500755017)))) (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 109411541508227)) (leaf 40266702889)) (.fork (.fork (leaf 5021748) (leaf 140204713140347)) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 4424165) (leaf 132506789388457)) (leaf 452637237995)) (.fork (.fork (leaf 56007327) (leaf 1138976170883397857448144502860)) (leaf 83022725570691))))) (.fork (.fork (.fork (.fork (.fork (leaf 625) (leaf 102814874558491)) (leaf 58383297)) (.fork (.fork (leaf 4506097) (leaf 139105066262651)) (leaf 476665144109))) (.fork (.fork (.fork (leaf 4407743) (leaf 129207851573347)) (leaf 437603017411)) (.fork (.fork (leaf 55417431) (leaf 1049843277800703140339202981928)) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 4243787) (leaf 119311441764505)) (leaf 45099130993)) (.fork (.fork (leaf 53778831) (leaf 822024830477183337389646970892)) (leaf 57731273482279))) (.fork (.fork (.fork (leaf 4456873) (leaf 136903762026649)) (leaf 461496689413)) (.fork (.fork (leaf 56695539) (leaf 1228113899115955198964373258352)) (leaf 95115071037483)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 100617059377319)) (leaf 57842559)) (.fork (.fork (leaf 4489725) (leaf 138005018599603)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 4407683) (leaf 125906229502117)) (leaf 54225993848)) (.fork (.fork (leaf 55024167) (leaf 990414902064898750246514917392)) (leaf 70926621089889)))) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 114912724066449)) (leaf 42817151055)) (.fork (.fork (leaf 53205321) (leaf 747768376060085867642511212558)) (leaf 53332689936415))) (.fork (.fork (.fork (leaf 4440525) (leaf 134702322065461)) (leaf 455858856691)) (.fork (.fork (leaf 56335047) (leaf 1183538385630951721292142985310)) (leaf 86322065858587))))) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 106114751783085)) (leaf 58384725)) (.fork (.fork (leaf 4538769) (leaf 140204577906811)) (leaf 29140078338053))) (.fork (.fork (.fork (leaf 4424081) (leaf 131403384971311)) (leaf 444985893593)) (.fork (.fork (leaf 55777923) (leaf 1104319288879598739917588643902)) (leaf 70927023824991)))) (.fork (.fork (.fork (.fork (leaf 4260193) (leaf 121509793800333)) (leaf 48453926946)) (.fork (.fork (leaf 54303183) (leaf 841863304062557166928214392852)) (leaf 62129454243913))) (.fork (.fork (.fork (leaf 4465183) (leaf 136905775456473)) (leaf 464584073995)) (.fork (.fork (leaf 57072417) (leaf 1257824460501553204927940493436)) (leaf 97318389293101))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 99517815234611)) (leaf 57645927)) (.fork (.fork (leaf 4489643) (leaf 138004616012003)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 4309295) (leaf 124807791796355)) (leaf 52883652708)) (.fork (.fork (leaf 54843921) (leaf 985462537371051437238592258062)) (leaf 69826438291503)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 112711552966797)) (leaf 42414448713)) (.fork (.fork (leaf 52822711) (leaf 732911281978543932467369525284)) (leaf 48933703852041))) (.fork (.fork (.fork (leaf 4432411) (leaf 133605897822307)) (leaf 454248047345)) (.fork (.fork (leaf 56171187) (leaf 1143928535577245169356555534414)) (leaf 85221748859011))))) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 106113677861009)) (leaf 58384687)) (.fork (.fork (leaf 4522433) (leaf 139105067229307)) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4407791) (leaf 130304007577645)) (leaf 443375084243)) (.fork (.fork (leaf 55597677) (leaf 1074605100974805312646807699506)) (leaf 70927023743073)))) (.fork (.fork (.fork (.fork (leaf 4260105) (leaf 120409073868827)) (leaf 46843117578)) (.fork (.fork (leaf 53975463) (leaf 831958574674831012416107118608)) (leaf 61029808365639))) (.fork (.fork (.fork (leaf 4456927) (leaf 136905372803241)) (leaf 463107498759)) (.fork (.fork (leaf 56892171) (leaf 1247920940039696207939779362936)) (leaf 96216999387271)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 101716973658265)) (leaf 58039191)) (.fork (.fork (leaf 4506027) (leaf 139103053652125)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 4407707) (leaf 125909316690019)) (leaf 435857973953)) (.fork (.fork (leaf 55220799) (leaf 1010224360840251973481186525208)) (leaf 70926889590849)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 119307280507029)) (leaf 43488321625)) (.fork (.fork (leaf 53582199) (leaf 792339655980340863884071403552)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 4440571) (leaf 134705812644067)) (leaf 460020114175)) (.fork (.fork (leaf 56498907) (leaf 1223161534422098876556561989742)) (leaf 89619526868995))))) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 107211712913411)) (leaf 38118957065)) (.fork (.fork (leaf 4563499) (leaf 140204578824383)) (leaf 35737953542185))) (.fork (.fork (.fork (leaf 4424109) (leaf 132504104607917)) (leaf 451026428647)) (.fork (.fork (leaf 55941783) (leaf 1109271653573455062324326301760)) (leaf 72020360470531)))) (.fork (.fork (.fork (.fork (leaf 4276565) (leaf 121510330736797)) (leaf 50467438656)) (.fork (.fork (leaf 54483429) (leaf 886434585716887172541300916262)) (leaf 65427989127267))) (.fork (.fork (.fork (leaf 4473269) (leaf 138001394393243)) (leaf 466060649233)) (.fork (leaf 57252663) (leaf 97318524526737)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 99516876496949)) (leaf 57613155)) (.fork (.fork (leaf 4489617) (leaf 138004481728683)) (leaf 470490374939))) (.fork (.fork (.fork (leaf 4292987) (leaf 124806046703747)) (leaf 52212482138)) (.fork (.fork (leaf 54696447) (leaf 955748349207967563039883952259)) (leaf 68723570810925)))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 112706183635021)) (leaf 41206341687)) (.fork (.fork (leaf 5218380) (leaf 688339999733990169691568619526)) (leaf 43433863667727))) (.fork (.fork (.fork (leaf 4424185) (leaf 132507057627309)) (leaf 453979579121)) (.fork (.fork (leaf 56138415) (leaf 1138976170883411369896697168012)) (leaf 85218258313243))))) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 105015105675311)) (leaf 58384681)) (.fork (.fork (leaf 4522395) (leaf 139105067032699)) (leaf 476933612333))) (.fork (.fork (.fork (leaf 4407775) (leaf 130303738880045)) (leaf 440556167885)) (.fork (.fork (leaf 55450203) (leaf 1054795642494563965795006758954)) (leaf 70927023611969)))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 120406926319643)) (leaf 45636067449)) (.fork (.fork (leaf 53942691) (leaf 827006209981051255051862458382)) (leaf 61029808201775))) (.fork (.fork (.fork (leaf 4456897) (leaf 136904835899561)) (leaf 461765157637)) (.fork (.fork (leaf 56728311) (leaf 1238016210762704572061983604852)) (leaf 95119231787051)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 101716973494325)) (leaf 58006419)) (.fork (.fork (leaf 4506001) (leaf 138005287166179)) (leaf 473711993635))) (.fork (.fork (.fork (leaf 4407695) (leaf 125908377247941)) (leaf 54628696190)) (.fork (.fork (leaf 55056939) (leaf 1010214688548219814063071363096)) (leaf 70926889525313)))) (.fork (.fork (.fork (.fork (leaf 4227409) (leaf 118207768879239)) (leaf 43085619283)) (.fork (.fork (leaf 53401953) (leaf 747768376060085868192602603534)) (leaf 56628003282983))) (.fork (.fork (.fork (leaf 4440549) (leaf 134702591025205)) (leaf 457201197817)) (.fork (.fork (leaf 56367819) (leaf 1193447346517305449837751713954)) (leaf 88521223381137))))) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 106115557138605)) (leaf 58384753)) (.fork (.fork (leaf 4555249) (leaf 140204578660475)) (leaf 34638307647519))) (.fork (.fork (.fork (leaf 4424093) (leaf 132503030833297)) (leaf 445254361817)) (.fork (.fork (leaf 55810695) (leaf 1109271653573446052925511303232)) (leaf 72018749857795)))) (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 121510062301261)) (leaf 49796268086)) (.fork (.fork (leaf 54335955) (leaf 846815668756404478836625522710)) (leaf 62129856897071))) (.fork (.fork (.fork (leaf 4473241) (leaf 137997233135739)) (leaf 464852542219)) (.fork (leaf 57105189) (leaf 97318390276241))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 100615582834823)) (leaf 57809787)) (.fork (.fork (leaf 4489665) (leaf 138005018271867)) (leaf 472101184289))) (.fork (.fork (.fork (leaf 4325663) (leaf 124808194449539)) (leaf 53689057392)) (.fork (.fork (leaf 54876693) (leaf 990414901474535384244131266576)) (leaf 70926084087889)))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 114912723574861)) (leaf 42682916941)) (.fork (.fork (leaf 53008689) (leaf 747749031476021552104815771662)) (leaf 53331750395977))) (.fork (.fork (.fork (leaf 4440493) (leaf 133606032564323)) (leaf 455590388467)) (.fork (.fork (leaf 56302275) (leaf 1168690358751333830316596461656)) (leaf 85222285795459))))) (.fork (.fork (.fork (.fork (.fork (leaf 647) (leaf 106114751766673)) (leaf 58384705)) (.fork (.fork (leaf 4522493) (leaf 140203907735727)) (leaf 11545476112387))) (.fork (.fork (.fork (leaf 4407803) (leaf 130306960662733)) (leaf 443643552467)) (.fork (.fork (leaf 55630449) (leaf 1084509830362490931463398277174)) (leaf 70927023808609)))) (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 121506840682651)) (leaf 47380054034)) (.fork (.fork (leaf 54139323) (leaf 836910939368709853920291733522)) (leaf 62127843418185))) (.fork (.fork (.fork (leaf 4456945) (leaf 136905372803301)) (leaf 464315605771)) (.fork (.fork (leaf 56924943) (leaf 1247920940039705221737177612408)) (leaf 96218744217647)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 601) (leaf 102814740209691)) (leaf 58203051)) (.fork (.fork (leaf 4506057) (leaf 139104664461493)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4407731) (leaf 128108474212521)) (leaf 437334549187)) (.fork (.fork (leaf 55253571) (leaf 1020129090227928585098253926428)) (leaf 70926889590897)))) (.fork (.fork (.fork (.fork (leaf 4227457) (leaf 119309428007063)) (leaf 44562194537)) (.fork (.fork (leaf 53746059) (leaf 817101480593356629586108497930)) (leaf 56631493189671))) (.fork (.fork (.fork (leaf 4456849) (leaf 136901614280857)) (leaf 460288582399)) (.fork (.fork (leaf 56531679) (leaf 1228113899115946189564484649072)) (leaf 94018647187587))))) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 107213323526147)) (leaf 39058595863)) (.fork (.fork (leaf 5014110) (leaf 140204578889919)) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4424129) (leaf 132505178579145)) (leaf 452368769771)) (.fork (.fork (leaf 55974555) (leaf 1129071441200555326253214793800)) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 4276583) (leaf 124801751244899)) (leaf 51004375112)) (.fork (.fork (leaf 54516201) (leaf 935920755438411884356153589818)) (leaf 66524816023605))) (.fork (.fork (.fork (leaf 4473305) (leaf 138003407790235)) (leaf 466329117457)) (.fork (leaf 57285435) (leaf 98416693764227))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h ori sub fit),(bLLLLR h ori sub fit)⟩,⟨(bLLLRL h ori sub fit),(bLLLRR h ori sub fit)⟩⟩,⟨⟨(bLLRLL h ori sub fit),(bLLRLR h ori sub fit)⟩,⟨(bLLRRL h ori sub fit),(bLLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bLRLLL h ori sub fit),(bLRLLR h ori sub fit)⟩,⟨(bLRLRL h ori sub fit),(bLRLRR h ori sub fit)⟩⟩,⟨⟨(bLRRLL h ori sub fit),(bLRRLR h ori sub fit)⟩,⟨(bLRRRL h ori sub fit),(bLRRRR h ori sub fit)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h ori sub fit),(bRLLLR h ori sub fit)⟩,⟨(bRLLRL h ori sub fit),(bRLLRR h ori sub fit)⟩⟩,⟨⟨(bRLRLL h ori sub fit),(bRLRLR h ori sub fit)⟩,⟨(bRLRRL h ori sub fit),(bRLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bRRLLL h ori sub fit),(bRRLLR h ori sub fit)⟩,⟨(bRRLRL h ori sub fit),(bRRLRR h ori sub fit)⟩⟩,⟨⟨(bRRRLL h ori sub fit),(bRRRLR h ori sub fit)⟩,⟨(bRRRRL h ori sub fit),(bRRRRR h ori sub fit)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr_0 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x7940f581f303f6181c14382f503da17fc10585fb052214ac29e84cf09a21844145828d04320c1410981ff041a0c322fdc00100120054003801300220cbc1a1847d08fe1274018803f0472088410d85f7028a0c6c18c820d06260864190821f064e088c19582330bf6026c08480cb022a030c06280c7019204042fc853d0a72150c2eb828d052a12c4249830d074a0e840ff81f703de0bfc17b828903c20e641ce82e7051e0a4c27784df09e217642f5849704b615cc14145f9801200540038013000a004423e847f093a17dc0a28611052e148c29585290a3a14642eb828d0926147c18685f303fe07dc17f828907560ebc147829309de176423984790bf20fe42ef46078002002400a800f000e004c008832f068611f423f8481006209c401f85f7028a140429385370a22141427f861105220a3410c830906320824188820b062e17fc185831f03da0bf40fe81e705120c0c0f082ed0516075c17384b1039a0b7c0e181b905b2181c0b482a702b60a8414d826d0892183414b860b065608cc30083a507420e641ce828f052613bc25b84bd09be13c42ef80ef022203cc08a80d3020a171c2f5849704b615cc141460d801200540088017003208ec2fb8145071613dc1d983ab075e18041478293044613bc25b84bd09be13c411885df01de044409b80f3022a04ec06981050266171c2e285eb0b221254272844d047a09fc1428281069e0d742b446058002002c00480150006003c0038013076e0eec1e3847d08fe1204138827b04d2052c0a78605050e149c29b85110a0a1194235861105220a34135827904320a6418c815304160a842ff830b02b607b40fe82a703ce05a40f0816f03ae05d40e6817d038606140dc818d032a0b04164860704fa126c21f828b04e60c0c15781eb02ee07940bf81df030e07540c781cb032e070416181b7035e0b2a303c0010016001c00983bb08fa09ec16982d1059606dc16181c1032e072c0c781d5030e077c0bf81e502ee07ac157830304e6126414546058002002c00480150006003c0038013077611f423f84810c0a0f241e583df083e0f6c21d860704f209cc13e81ed0bfe082c30682910a5614f426784d10c220a2c1468219060a084c0ff820d061918360048015000e004c008847d08fe005c138827b007e08ec11c822104360c6c18c820d06260864190821f064e0cac2fc85390a860a3414a830d03fe07dc18281ef05fe0a2c17b8289096207841cc839d03ae0a3c14981cd09de070c0dc82d305960b0c0cb818f030e05fc0bb82af02d20a9c0ad82a1053609b425b84bd0bbe164409b813b026517e60048015000e004c008847d08fe09c413d85f7028a184414b85290a3a1464146830d03fe07dc18281ef05fe0a2c17b8289092607841d583af03ae0a3c14981cd09de070c0dc82d305960b0c0cb818f030e05fc0bb82af02d20a9c0ad82a1053609b425b84bd0b52177c06780f301dd1816000800b001200540038013076e0eec23e847f090209c413d803f0472088410d826b0c0a0a64148815306360a84106815b054e05a40b7817502fa06140c6819503360b1c2fc82790a4a14d4281828d061a07fc30681ed0c22086418c820b061618240fe82c9033a065c0c7818702fe05dc1578273093210fc145827d06060b3c0f581b505e606fc0ee81d3039118460048015007e08e410f832706560a5427b82968c1b00fc11c85ff0c1a082c07a8319022a0864084821f064e0cac2fd45f98016001c009847f001a09ec01f823905820b242fc827d05a206dc0e081cb03aa077c17a81ed0bfe082c18c8219043e0c9c19585fb0212045407a860d0b0e07fc250830d051917ee00480150006003c1ea85fb052e13dc14a85270a4a16722fcc00100160eec13d843f0bf209cc0f682af05ea05dc0ef817f03aa061c0e5818f0382065c0db82c3035e0b2a304c1ad0c1206d40ee81bf03a60722307c00100160eec13d83d9087209cc13e82ad05a205d4164817d058206140ca818c8c1b002c003801308fa00342fc83050b0e1264145460b80120054001800f000e004c1e3847d08fe06b40da81bf0392074c0ee81e303d2182414385370a0a0a5c1468329043a085c18b8209061207ec0f9830103d60a2c0f2849b03be09f40ea82d1039607040db4609800e004c23e847f05ea0bcc0ef81eb03aa072c0e081b705a209f424d84a305160a34181830b03f9181e000800b0006003c1dd83c704e209ec20f846507b610ec1de8279050e09cc13e826905ea052c0ef814f03aa05440e5829f038205640db82a505a2059c16482ad058205d40ca817d031a06122ffc20503fe17fa302c00b00120054001800f000e004c1ea800d0a22143c26684cb0b3a161c084811501e9180e00480150006003c0038013078e11fc01f85250a6a140c2358295052e0a34143832b05e60c940f5821703e60c5c0fd82090611180600480150006003c0038013078e11fc0f282f503d60a1c0f985270a0a07ec14a828d064a0c2410b8317041117fe003801308fa11fc0fa830503fa0a2c18584a5051917f6000800b077609c413d83dd087a0efc139827d04d20b440a582c905320b040a9819502aa06340ac8185054a05f40b38175055917ee00480150006003c1ea85370a6a16722fcc007002611f423f849b09460a2c1468305061a07fa2fbc141027d) (ReplayFast.packedGroup 4 0x72c0ea81df05ea07b42ff820b096212942678493051a0a4418d8319041a0c4c10c8321061a087c19381ff04460cac0fb823303de0bfc17b828903c2075c17381cd038606e416982cb0586065c0c7818702fe05dc1578169054e056c0ab829d04da11243038543052a0e941d08399073a0a3c14984ef096e12f426f84f10bbe03bc08880f3022a035c07b85d90b32125c12d85730505181e005800f000a00442fb81450c0a0f341ff8611052e146428f83ab075e181c147829307f213bc25e84df0bbe16b407780f301a11816000800b00120054001800f000e004c00883b707720eec1e3847d08fe1204138827b0bee05141378605077a0f6421c826b04e609f40a68151053e05641528167055a05d40be8185031a06540cd82c7059e06d40df81c903a60774307827909f6149429a850f0a0611ac27c861105220a34143821905e60c640f5820b03e617fc18581fb03da0bf40fe83090c120a24181820906220b241458317033a12c4249831f032e063c0c3817f02ee0abc0b482a702b60a8414d826d0892181c3018399073a0a3c14984ef096e12f42d485df019e03cc077460780220eac1d7828f052613bc25b84bd0b52177c06780f301dd183e00480150006003c0038013078e11f423f848104f6183c16081b7059207040e581d503be)) (q (ReplayFast.packedGroup 3 0x11fc01f82390442086c302842108ce0f0413c828704d617f40db81c1039607540ef82f503da17fc10585f705160c140ff860706360c641068219061a1844294828c8c0f00040058009002a000c007800700260edc1e3847d08fe120401f82390442086c302842108ce0f0413c828704d617f40db81c1039607540ef82f503da17dc145830503fe14f429c8291051a0c6c106830c8bef00040058009002a000c0078007002600441db83bb065e0d0c1e3847d08fe120400b803104e209ec01f823b0472088410d85f7028a18141e683cf0842119c1ee843d077e0f0413c828704e609f4134826b029617f414c81b70382) (ReplayFast.packedGroup 2 0x800b00120054001800f000e004c1db83c708fa11fc24086050842119c1e08279050e09ac2fe81b70382072c0ea81df05ea07b42fb828b060a07fc30385ff052214ac2688611051a08641868213041917fe000800b00120054001800f000e004c1db83c708fa)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_0 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_0).2 = 0x10000000100002001000000001200000200000080000000050400800091010260 := by rfl
theorem last_0 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000000100002001000000001200000200000080000000050400800091010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_0 ok_0
set_option maxRecDepth 65536 in
private def pr_1 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x183c5001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_1 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_1).2 = 0xa0000000 := by rfl
theorem last_1 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0xa0000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_1 ok_1
set_option maxRecDepth 65536 in
private def pr_2 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x180e000800b0006003c003801300220edc1dc83bb078e11fc240844b07a60f442118469002e09ac137827904f60a1c01f823b047208842fb81450c1e06d40df81c903a6077417984a3099a10e421f828d052209a4139830d0616052c0ff820b06260a64182831902a607b417e821906420a8417a82890bf2056c0ef8399073a05840ea828f0526059c0e582ad038206dc0d782cb0586065c0c7818702fe05dc15a861504da0f5c25b84bd0bf6164c1a2810704ea045420484eb01f21692307c0010016000c00783b707720eec1e983d1084609ac137827904f6183c0bd81830316064c15f82c7035a0b3c164827d058210e421f819504d209cc0c6814b030a0a640be815302ea0a84156815b02ce05822fdc003001e00441e3844b08d2005c143823b0bee051420281b505ae06fc13f81c909c2114c0e9859b03ba03dc179811503d60bf408383030512164c0fe8399096e0c2c189828e8c2b00040058003001e0edc1dc83bb07a60f44211826b04de09e413d814d05360a840ad816102ce1854139843f07b209f413482d102960b2414c82c1053a0654151818d02ba06140b1817d02d205d40b746158002002c001800f076e0ee41e983d1084609ac137827904f60abc156816902ea058c0be815d030a0a8c0c6829d032a0a64160814b059209a4168843904f9184e00580110896005c11d85f7028a1014212859b01c203dc09280f3022a04c40668107023e167c2c9858f07f6110409e85bd04a211c40a345ff800e004c23e847f0902084410585ff051a0c24185820903fa0c5c1818291099e0a2a2ffc007002611f424084d1094a0a4414583170606082410181fc8c1b00040058009002a000c0078007002600141db83b907760f1c23e847f09020f4c1e8842308d209ac137827904f60a1c0a6803f0bee050c0a2860f02f6060c0c58193057e0b1c26f84150832107420d860d05920b040ca85ff031a09dc0c2835902fa05d4308827506620d14309860503fe185413982ad02ce05840ad82a102a60a6c14c826d029609a421c827d059e06d40df81c903a6077417981eb03e607ec2fd820b0c060a3429c84d1094a0a5c148828b06560c14181821f05fa07f414482030c2e0824149831f062d180e001800f000e004c0028011078e11f4240844b08d20a1c2fb8145084a0c241858209062207f40fa830303da0bf414582f5051212c426781df0522075418b81cb03820b5c13f84530c2e0a4c18f85f90c060e641f3828f096e13142ef85a901de03cc06746178012000c0078007002600141e3847f090217dc0a18333073a0e042bf854b0096018402745fb801200540038013000a120401f85f702860ccc10883190bf60a44113853d0a960a5c1c0832b0526087c18f46158002002c001800f000e004c1e3847d08fe1204211846904f209ec143860f02f6060c0c58193057e0b1c24c84a1099610fc145828d052209f418c82cf041606d418581bf03fa072418181d303d60bcc0ee460f82e6183a309c005007e08e411085f702860ccc10c8321043e0a4c1118381044e152a308c2b30c1f00040058003001e0edc1dc83bb07a60f44135826f029a054414f815902be05940b682ab02ce09cc0b083d902b609a4150814b02a60a62306c009002a000c007800700260f1c23e847f08d20a1c01f8239044206b430481b504320c840df821f0bf20a4c0e4832b073a074c14b828903ba14e4179828d05fa0c340ff81f7060a0bfc14582f50936077c13e81d505a2072c0e081b68c1700040058003001e001c0098011076e0ee41e3847f08960f4c1e8842308d2005c135826f04f209ec143823b0bee051420284250906121424384a1087e0f64146827d04d20c340a581ff05320c140a981ed05420bd40ad81df02c207540b381cb02da07040db82d105920b040ca818d030a05f40ba82b302de09d40b485a102c6038c07c815d01e6045415180cd019e041c14e85a904da0f5c2c984af0b3d17ee0048015000e004c24082110632085c148821d0a7a0ca414b45ff8002002c001800f076e0ee41dd83d307a209ac137814d02a20a7c0ac815f02ca17fc15c827303160aac0c1817b02e51826001800f078e11a414381ad0c1206d40fe81bf0bf607240f581d305e60772301c0090bf20e8c30146098006003c0038013078e11f423f848108d20a1c30281ff0c0e0a2c18281ed05ea077c0ea81cb038206dc168827d09461334146829106160c641054607800e004c23f8481094a133c146829106160c641054605800e004c23f8481040a0c34105828d0632134414846038002001419685f702860ccc10f85f904460e1c114854c8c03002400a80070026120401f82390442086c109831b04320a4410f853d06560a5a2ffc0010016000c007800700260edc1dc83c708fa11fc24083d307a2108c234826b04de09e413d8287007e08e4110821b09321284265843f07b20a2c146829104fa09a418d814b041a0a64186815303fe0a84182815b03da058417a816703be05b40ea8173039605ec0e08183036e062c16882b905920b022fec009002a001c0098481007e084418c821705220c9429e832b052d17ee001800f000e004c1e3847d08d20a1c0fa830303da0a2c17a849b03be09f40ea82d1039607040db45f98012005401f8239043e0c9c19582950a860a5a2fbc141027d) (ReplayFast.packedGroup 6 0x3c1e38469050e18041c583b3036e0b640e081cb05be07540ef82f503da0bfc0fa828903fa0eac3018607051e086426084bf043e0a0413f8223068e0d6c11885688bf3000c00783c7084611a413c827b050e183c0da81bf0392074c0ee82f303d61804181830503fa07b417e82030c060bd414481df0756075414781cb097a070413681b7035e18541658177058605fc0cb818f030d18160048015000e004c23f803f0472180427b830d0c0a0a3410c8529064e0a52301c009002a001c009847f007e08e430084f706220c4c18c830b04320a3419385290529183600480150006003c003801300220f1c23f844b08d20a1c01f8239044217dc0a28405084a183c0da81bf0392074c0ee82f303d607cc0fd860109ee12c4252828d061a0c240ff81f70c1a0a241d783ab051e0c4418c821906420c9c149829509e2146c2f9859f027204ec09a460d8012000c00783c708d20a1c30781b5037e07240e981dd05e618041c583b305fe0bf417a81f503be07f40ea860703960b7410c81c10502087c16b8347044609fc118835b0ad11806000800b0012000c0078007002600441db83b907760f1c23f848107a60f442118469005609ac137827904f60a1c2fb81450c1e06d40df81c903a6077417981eb03e607ec2ff8601041a183430184b1094a133c24d849909260a34148827d04e60c3418481ff03ee07bc17b81e103ae07340e181b905a60b2c1618197031e061c0bf81770bf2086418f86090632181c164831103fa0b040fa819503da0bf40c682f5051206140ef817d03aa05d430881cb05ba0ab40e08167036e0b5c0b0861502b609b415083d702a60a640a582690c26095425e845508a60a3c140827f06ee0e641a9834706b615fc2b4806900ea01c2309c0130022112c00b823b0c260a4c1c9828f096e164c09986170276136c09b85de8bf3000400580090006003c0098011076e0ee41e3844b07a60f442118469002e09ac137827904f60a1c01f823b0472088430781b5037e07240e981dd05e6087c2fc822306560e8c1188237052e182c19086090632181c164831103fa0b040fa819503da0bf40c682f5051206140ef839902fa0754147817503960ab40e08167036e058430a815b04da0a841eb85fd096e054c2c982990266052c09d8269026e185c26d85de8c1700040058003001e0edc1dc83c707a60f44234802b04d609bc143814d0bee051430581f503fa0c2c18985fb04da0a6c30a82a1036e0b640ad81c102c2072c16f816703aa0ab40ef82b505ea0bfc144839d07320a4c14784f109de186c30c8255098212fc140827f06a60d9c1a3835b0ad1186e001800f00220f4c21185f7028605142028425018a03bc08880cb01e6045404f80d1020a16b42f7840b0a6216aa30cc015000e004c008847d0bca177c2a084b90bde09d4078834501e609fc06b84950bb117ee001800f00220f1c2258469002e0a1c11d83d70bfa17ec0e081cb03aa077c17a82ff05120e741cc8293051e13bc25b85df0b2604dc09d81328bf700040058003001e004c00883b70772112c1e983d10846005c135826f04f209ec11d860f036e0b5c16882c9058206540c6818502fa05d430882ad02ce05840ad82a102a60a640a582690c260a4c1cf828f096e164c09986170276136c09b85de8c2717dc0a284f10c2e184a2fec003001e00141e3846900560a1c3078255097a114c147837706da0e642be828906e60bfc13f82f505ae077c0e081d50395182e000800b0006003c1db83b9078e0f4c1e8842308d200ac135826f04f209ec14385f7028a183c0da81bf0392074c0ee82f303da0bf417a828903be0e740ea829303960b7427881c1036e0b5c1688615059209b416083d7032a06340c2817d02ea1844156816702c2056c15081530532052c13486170c26095422a8453050209fc1a98367068e0d6c2b446138022112c00b823b0b260fdc13a834504fe138430946178006003c00883d30846005c11d85f70286051420284250166037c08380cb01e6045404f80d101ee16b42cb840b081e16aa301c0010016002400a8003001e001c0098011076e0ee41dd83c708fa11fc240844b07a60f442118469002e09ac137827904f60a1c0a6803f0476183c0da81bf0392074c0ee82f303d607cc0fd85ff042e0a2c18181fd0406180c13e8617034a0b2416182c1032e06540c7818d030e06140bf817d02ee05d4308860b051a142c28685290a7213442508297052209cc19582ad043e0c940b38219052a0584302831902b607fc18882a1060a0a6c17e826d05120f5c1cc828f096e12f42c985e1026604ec09b460b80120054001800f000e004c00883c70902112c2348017050e08ec2fb81450c1e06d40df81c903a6077417981eb03e607ec2ff830d061607fc1058313060a07b417e82f50512077c0ea81cb038206dc30a826d07ae182c10c831f063217f4148852b052a0e741cc8293051e17ec25b84bd068a164c13a8107081213ac2d2811501f1182e0048015000e004c0088481093a112c00b803f047608e4110860f043e17e4195839d07320a5c147853d0a7212dc25e82910b260c64059832101960a4c05485fb0bae0d14305461780120054001800f000e004c1e3847f08d20a1c01f860905a208640db821f03820cac0e5829703aa14e40ef828d05ea0c340f681ff0609)) (q (ReplayFast.packedGroup 5 0x53401f8239044217dc0a284250c0213dc2fc8609041a18140ff81f703de0bdc0f081d7039a070c0dc85ff051612c424d849904fa09cc16982cb0586065c0c7818702fe183c131829b0c2a0a840db82d902b607040b081cb02ce075415681df056a0bd40f682ff03ea0a240fe83af0c0e0864190832705260a5426f84f109de146c2f980dd01e603bc07885df0bd612e42708275068a09fa307c009002a000c007800700260f1c23e847f090211a4143803f0472183c0da81bf0392074c0ee82f303d607cc0fd860109ee1824106860503fe07dc2ff828b094a133c14682910612183410c8327052a18441eb826d0c2a06dc0e081cb03aa077c17a81ed05fe07d414481fd0756180c147460d8006003c0038013078e11f423f848108d20a1c30781b5037e07240e981dd05e607ac0f981fb0c0217fc14584a5099e0a3414883090632181c18881fd051e07d41d582fd051118460048015000e004c008847d089617dc0a28405084a180427b85ff051612c428d851f0be6167c09c813b026917fe001800f000e004c1e3847f090211a4143860f036a06fc0e481d303ba0bcc0f586010c12083430281ff06060c140fe81ed05fa080c17a828903be0bac1d783ab03aa072c0e081b705ae185413683d70bfe0a3c189860306160a44268828c8bff002c00480150006003c003801300220f1c22583d307a2108c2348017003600c40068287007e08ec11c85f7028a1014212860f036a06fc0e481d303ba0bcc0f581f303f617fc10b86010a6613dc1da83b30bf2131c25b85930166037c0838133019603cc08a813b012602bc06680f7026e167c2f085df0a36143414a85f1064e0c9426684cb063e088c2c38293046a137c27685970b3609fc22b823f04b60a141ae85748c13002400a80070026120401f82390442086c30084f704260c6c10c8291064e14ac14a46158006003c211827904f606bc30a82cb02ee0b0c0bf8197031e061a2fcc009002a000c007800700260f1c23e847f0902108c234802b04f20a1c01f82390c1e06d40df81c903a6077417981eb0c0213dc12a85f9052214ac26784d1052a0a2c1468327060608640fe82130616083418986050c1207fc0d28305058607b417e819705ea0a240c781df0756061c0ea828f02fe072c25e8177038209b40db86148bf3000c007800700260f1c23e847f084611a413c827b050e00fc11c82210436183c0da81bf0392074c0ee82f303d607cc0fd831b041a18140ff81f703de0bdc0f081d7039a070c0dc85f90516129424d828d04fa0c2416982cb0586065c0c7818702fe05dc308861504da0f5c25e845508a61832308c0090006) (ReplayFast.packedGroup 2 0x2400a8003001e001c009801108fa112c2118469002e08ec30085330bf217fc14584a5099e183c2fb826d07ae12dc30885930be202cc06580ae8bef00040058009002a000c0078007002600441db83b907760f1c23e83d307a2108c234803904d609bc13c827b050e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_2 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_2).2 = 0x10000000100002001000000002200000200000080000000050400800091010260 := by rfl
theorem last_2 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000000100002001000000002200000200000080000000050400800091010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_2 ok_2
set_option maxRecDepth 65536 in
private def pr_3 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x183c5001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_3 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_3).2 = 0xa0000000 := by rfl
theorem last_3 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0xa0000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_3 ok_3
set_option maxRecDepth 65536 in
private def pr_4 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0xc2c19281ff051a088c19583050a16143429c84a1045e0a5c139855b07520e9c1568415067a0a3c144816705fa0584179815b03ba17ec2ff81d30296072413481bf077a06d413582cf029a068c0a8829b05820a7c13682b902b212dc25e8277054a17842078271022210141eb811501ee165a308c007002611fc2408295007e08e41938219094a133c146829106160c6410546218002002c0048003001e001c009800500220edc1dd83c5078e0ce41a0847f09020a5401f8239064e08642fb8143028a0cfc31084b1094a133c24c8493051a0a441398319055a059c0b0815b0bf617fc0a58269077a09ac0a6815105360a7c136815908920a94138840507ae184419d855b00a208bc030822300960c942bf8217074e186c1444611800a004419c8341052a00fc11c83270bee050c0a2833f0c2207ec184820906220c5c10b831f064a088c11782370ab610541bf84010526180414784b70c4518060048003001e001c0098005078e0ce423f8481002e009401c823b0bee0ea413183770afe012c030804d0a8a092c1b98601027a09440a3837506de15f2311c01704760a3c27784bd0bbe164c09b813b026518460048003001e001c009800500220f1c19c834108fe120400b823b0bee050c0a2833f03e607ac17d86110512068c1d382c10afe065415c804b031a01840c2805102fa156c1598415067a09d413b841107ee103c2d08597023204c4092462180120054001800f000e004c0028011078e0ce41a0847d08fe120400b8295007e08ec2fb8143028a0cfc1458303060207ac17d81fb05e60a2410081dd074e0e441c6820703a615fc0e4804b037e01840da8051059e156c0d18415067a0cec16081950572063413b818502fa0acc13a84090c3e0c24146850b0a1a14e4268829705220cac18a8325042e0c7418b8293061e0a3c27584b90b4a178c07c81150221187e00480150026004400b8295007e08ec104820f0c3e145428b853d052e0cac1928217063a08441498311051e13ac25c85a50bde0464098812c8c3f002c0048015000e004c0088481093a005c14a803f047608e4193821905220c6418b8311042e0c7c14783250526131c27584b90656169414b80b901f214e429880cb022a028405481110bae178c24284890a7616c2306c0010016000c00783b7078a107c211826b04e20534306815102ce0a7c15281588c3b000400583bb087e18541398153055a0a840b3816102b5186e003801308fe129424d828d04fa183c30b827905f60afc17881a103b60b340e881b3038e06f230cc0010016000c00783b7078a1194234826b04e20534306815102ce0a7c15281588c2f001c009847d090207cc18181fb05160c242678209062e0a4230ac00100160edc21c843b04d209ac14c814a8c2700040058003001e0edc1e2846508d209ac138814d054e0a6c0ad82a08c23001c009847d05e20bcc0f481dd0602074c14581c9093606fc13e81b5059d17f6000800b0006003c1e283d3077e09c413485fd0295183e000800b00120054001800f000e004c1db83b9078a0f1c23e84810a1e108420f846b08460a44137826b050e09c418b814d04120544184829f03f605640f982a505f6059c17881db03a2071c0de81b30c1a05d40be8185031a06540cd81a103520b340d8827d0376126c0e2828b039e0c040ec82f905dd1836000800b07760ab42fe827302960f64134460b8002002c1db83bb02da059c0b0815b0bfe052c13483bd07b209ac139814d055605440b2829f02be05622fec00100160ee41dd816f02d20a9c0ad85ff04de0f742fe827302a60ab40b385fa8bff000400583b707760a840a982990bfe09ac0b383db055a09ca304c009002a000c00783c5078e0a5401f853508d6108c14b828704e20cac153832502d2085c157831702ee08240bf8309030e07ec0c78301032e07a40ce82f10346076c0d581d10366071c0de46078006003c1e28163055205a413882af084605dc13c817f0586061c0cb818e8c0b002400a8003001e001c00983c708fa0a5401f817102ee05fc0c3818f032e06740d181ab036606f40e381d103b6181413c853508d6180c14b828703ba0cac17881d3064a07a40e48217037e0c5c0da8209059e0c2413e81fb09360c04145460580120054001800f000e004c1e3847d052a00fc16181a5035a06d40df81c903a607740f181e90c0a09f424d828b06060c040f581fb05e60c2414382090a6e0c5c14b821706560c92302c0010016001c00983bb08fa0b4c16881a7036e0b140e08199039606440ea818903be06040f2817903d60ac4181827309320a2a301c009002a000c00783c7052a00fc29a846b052e0a1c19582f3064a07ac10b81f3062e07ec10483088c03000c0078007002600441e2849d002e00c411d85f7028a0584152815b04e20a842258425080a108c14d826d07f60fac1eb858d0166037c08380cb01e6045404f80a9019a034407b80ff0bae167c2cb859b092611ec207845704b616ac2e784f10b5917fe000800b0006003c1db83c5029e0a640a8826b053e0f440ac82a504e117f6000800b076e0efc1e0826904d60a640a545fb8002002c001800f07720f140aa82a102b209bc15283d304e117e6003801308fa120414a803f04720c9c10c8213041a0c3418581ff04160c1418c828b099e0a422fbc141027d) (q (ReplayFast.packedGroup 6 0xa9c071815b01e60a84067829b0b52112413646118002002c00a8003001e001c009800500220edc1dc83bb078a0f1c19c834108fe120400b8295007e08ec11c8327043217dc0a18145067e17f40ba817d030a06340ca819b0342182c25884a5099e126c24c84930c220a34148827d04e607f418c82cd03ea06cc0de81c703a2076c30f827909f6108420f846b084613e4137826b050e09c40a682f102a20a7c0ac815f02ca0aac0b9817b0306062c0c983ad07520e9c14482fd05f6186c17981f3042e0c7c0ee81fb064a0a4c0e983090446137c0e48311045e06fc147855b036a13bc19d82cf034606740cb818f030e05fc0bb82b5055e09d40b484b90b4a0a9c071815b01e60a84067829b0b521124136461f8002002c00480150006003c0038013000a00441dc83bb078e0ce41a0847f0902005c14a803f047608e419382190bee050c0a2833f0bfa05d40be8185031a065430584b1094a133c24d849909261844146829104fa09cc0fe831903ea0b040d182cf036a06fc0e481d303ba078c0f481f103f20c1c1038315042a0c8c30f82870a6e119c1378615052e0eb41d483a705120bf417d81e503e6185c0ef81fb042e0c7c0ea8309064a0a4c0e583110446137c0e0828f045e06dc277855b05a20cec0d282c3032e063c0c3817f02ee0ad4157827502d212e42d2861301f209b408a84bd0222177a30ac0010016001c009800500220eec19c834108fe120400b8295007e08ec2fb8143028a0cfc2fe860b09621294267849b0932124c308828d052209f413981fd06560ca4192822f042e0c742ad83170c2e10541bf833b061e07ac17d829303ca0a240ef838d03aa0a3c0e584ef038206dc16881a50586065c0c7818702fe05dc15a82af04ea05a425c85a50c2603e41368115097a04442ef461f800e004c002801106720d0423f8481002e0a5401f823b04720c9c10c85f70286051419f85fd02ea05f40c2818d0c161294267849b09261844146829104fa07f418c81f503da0bd417981df03d60bf40ea81f30c2e0a240e581fb042e0c7c1d38391071a07041848325052606dc18882230656137c27882d1051e08bc14b81a509de156c161833d0676065c15d8277031e14c40c385ef02fe04b415a813104ea046425c85a48c17002400a8003001e001c00983c708fa11fc2408295007e08e419382190bfa05d40be8185031a0654145860b05220c64105820503fe0c140f681e703c2075c0e681c30372187c14685390a0a140c251828704f209f416081a3059e06d40df81c903a6077417981eb05fa0c0c14481fd074e080c14b820906560c5c19282168c3f00040058009002a000c00780070026001400883b907760f1c19c834108fe120400b8295007e08ec11c83270bee050c0a2833f0bfa0c2c0fe830303d607940ef81d5039607040db861f087a10fc30a826f04e6054c150815b0c3207a417d8301051207ec1d38391071a0c242bf86050c120824188804b02d609e418b828f00c2085c18f84c700a20c94149855b0656137c19d82970a6e0a1c17981dd03a607240df81b5035a069430382c302ba065c151818f053a061c136817f096e12f415a8275081213ac2ef85a50222045407c46198006003c1e283c703c607740e981c9037e06d40d681a50c3209e42358423050e09c417882a703b605a40e882af038e05dc0de817f0366061c0d5818f034606740cb46198006003c1e283c70bfa05d40be8185031a065416082c30346065c0d5818f0366061c0de817f038e05dc0e882af03b605a417882a7050e11a4138461f8006003c1e385fd02ea05f40c2818d032a066c0d0827d059a0b440d981a5037a071c0e881db0c3e0e9c14482fb03c60bc40ee828703a611ac0e48279037e0b040da82cf0345187e00480150006003c0038013000a0f1c19c834108fe120414a803f0bee050c0a2833f0afe012c03080510ab610541bf833d0676187c13c853508d60a5c143832b05e20c940f4821706020c5c0fd82090611187e00885f7028a17f40ba817d030a06340ca82c10586068c0cb82bb059e063c13b81b5030e06fc0bf81c9056a074c13a81dd0812078c0f482fb06020a240fd838d0c3e0c22305c009002a000c007800700260f1c23f8295007e08e41938219042608342fe817502fa06140c681950a7a144428784cd09a20a1c13c827d051a0b0418681a303fe0b3c18281b5037e07240e981dd05e607ac17e8303051207f41d3830b052e082c1958211064a085a2fec0010016002400a8003001e001c009800500220edc1dc83bb078a0f1c19c834108fa11fc2408017052a00fc11d8239064e086410985f70286051419f85fd04de182c0b9817b0306062c0c98619050e187413e860d04f20afc0d082cd036606f40e381d103b60bc40f4862103fa080c104861105161804148853d09961344139828d055a0c2c2fc816704160c4c0b0821102b6085c2fd85ff064a052c111832b04d208bc14b83bd0ab60ea41d3826b082a0cf41478289029a0bf40a8829b05e60a7c13681dd02b2112425b84bd03a60a940e48271037e10141eb81b50b260b3c08381a3022a0b0407b82b90b2e103c13b46018002002c00480150006003c0038013000a00441db83bb078a0ce41a0847f002e0a5401f823b04720c9c10c85f70286051419f8319062e082c1888217040a) (ReplayFast.packedGroup 3 0x800b00120054001800f000e004c0028011076e0ee41dd83c5078e0ce41a0847f0902005c14a803f047617dc0a18145067e17f40ba817d030a06340ca819b0342182c25884a5099e126c24c8493051a0a4413e8273059a06cc0de81c703a2076c30f827909f614d4210841f08d6108c27c826f04d60a1c138814d05e207a40f881f9060e081c18a821506461844301829703ba0cac19481d3064a08bc0e48217063a156c0df860f062e10541bf833b036a0a241878293059e0e3414781a309de06740cb818f030e05fc0bb82b5055e09d40b484b90b4a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_4 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_4).2 = 0x11000000100002001000000000200000210000080000000060400800181010260 := by rfl
theorem last_4 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x11000000100002001000000000200000210000080000000060400800181010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_4 ok_4
set_option maxRecDepth 65536 in
private def pr_5 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x183418c82190642087c149832b052e14e429b8535050e09e417a81df03aa072c0e081b705a206941618197031e061c0bf860f0c2a126424984f104e6184c0b382ad02ea0ad40be8275030a139c0c6819505760b0413b81a30a620b3c2f781b5025a06fc09881c90232074c2d281dd09720bcc14782fd062607d418581fc8c2700040058003001e0ee41e2860502b20584152815b04e20a841e9826e8c2b00040058007002600441dd847d09020e5c1ca8289007e08e4110821b0bee0514302815902be0594303829106360a2c182830305fa07f4179830b03ba0c4c0e9828f0392131c0df81b5059e068c1608195031a06140be817502de05a40b1815d0c2a1024241827504e60acc15546158002002c00883b9072e18541ee861104de0a8c150829d02b609b40b08449096e12f40b3861302da177c15984eb04e91856000800b000e004c00883bb093a005c11d860502b2057c0b2860704e6175c15580a90566032c13a80b909d612e42d2460f8002002c003801300220eec23e8481093a0e5c1ca8017051200fc11d82390442086c2fb81450bfe18140ac815f02ca181c148831b02a60a6c13684490c1e0a2c182830305fa07f4179830b03ba0c4c0e9828f039212dc0df81b5059e068c1608195031a06140be861104e6175c15580a90566032c13a80b9081213ac2d246118002002c1db83d907b609a413582990295184e000800b0006003c003801300220f5424e85f7028a181c06280ef019603cc04d80a9019e175c2d483db07ba10942ce460f8002002c001800f000e004c00883bb078a12041cb8395051200fc11c8221043617dc0a2860502b2057c0b2860705220c6c2588499092613c413982ab0c1e0ab40b382a504e2109430982750566182c0be81a3030a0b3c0c681b5057606fc13b81c90a62074c30881dd051e0bcc18982fd061607f40fa46138022005c11d84e707ee16942d480e301e6033a308c011073613bc25b85ef0b5203c407980ce8c1f00441cd8017047605d415a817d04ea061427383f7031a169415d811904ee04c4298812d0bdd1836000800b00120054001800f000e004c00883b907760f1423e84f707360e5c1ca8017051200fc11d85f7028a17fc302815902be0594105831106160a3c0fe84c703ea0c0c17e828b03ca129424c849303be09cc0ea82ab039605cc0e0817b036e060c168818b034a183429b846708d211ac14b826f04e209e419582a50586087c0b38197063e0ab40c78293030e13bc0bf8177056a0abc13a816909720a9c2d2815b01f20a8408a829b022209b425e85de8c1b0054001800f000a00441e3833906820e5c00b801d005600dc11d85ff0c0a05640af81650c0e0a1c17981dd03a607240df81b5059e068c0ce8197031e061c0bf8177055e05a430582750972130c2d28609017203e413080cb022a028405781110bbe095426084bf097a09b414d860103660b540de827f038e0b6c0e8828105d20d1c1ad8569069a0a1430682790be20b0429785410a760ae42aa8277048211642d7460d8002002c001800f07720f14210842304de09c415082a702b5182e001800f078a18140ac82b3056a05f4156818502ce0634152819504e20b0421182788c1300441cb8017047612e42f185a50222045407c46078002002c00480150006003c0038013000a00441dd83c5078e0ce41a0847d08fe13dc1cd8397072a0a2401f85f70286051419f860502b2057c0b285150a2e14f4288850f099a132c26784d10a260a5c143827904fa09cc145828d06560aac10f8173043205ec1098183041a062c186819303fe0afc18281a105fa0b3417981b303ba06f40e981c7039207440df81db036a0bc416782fb03460c0c16081fd032a0c2c0c6820b06260614108828f02fa085c18f81750566087414982ad0652137c0b3822f054a156c138833b084a101413a840909d616b42f780d101e603c2302c00100160edc1dc85ff02a2055414f815304de0efc1e0826904d60a640a545ff8002002c1db814f029a052c13583bd04d1180e0048015000e004c24084f70a6e144414b829106520c5c10e82168bfb000c00783c703c60bc40ee828703a617f40e481a3037e06d416746018002002c001800f07720eec1e281ab034606740cb818f030e05fc0bb860102d2180c0d082cd04fa10f421f826f04e60a84155815b02e60584153817b02ce09c40c18423031609e42ff81928c0700040058003001e0ee41dd83c5033606540c6818502fa05d4301815b054209bc1e983dd04e209cc15282ad02cd180e001800f078a0584153816704e205b4211817304f205ec15f81830326062a300c00100160eec0b782af02ea09cc0be843f030a09f40c682cd032a06840cd45ff8002002c1dd82c1057e06540d0818d059a061413e817d087e05d415682728bfb00040058003001e0ee41e2846708d211ac137827104f20a84160815b032a0a9c0c68169030a05bc0be81748bf700040058009002a000c007800700260eec1e3847d090213dc1ca82890a72141428184d1094612842528297050e09e4148827d04e60a2c19482ab043a05cc10b817b062e060c104818b0406064c0fe82bf0606068417d82cd05e206cc0ed81bd03a2071a2fcc009002a001c009847f090213dc29a850f0a060a5c148828d06520c2410e8209042e0c5a2fbc141027d) (q (ReplayFast.packedGroup 5 0xc00780070026001400883bb078e0ce41a0847d08fe120427b839b072e0e54144803f0bee050c0a2833f0c0a05640af81650c0e0a4430682fb0bfe0a34285850d0a72141428184a3094212942fd8297050e09e413e8273051608bc19582ab0606156c10f81fd082a0cec10c8203063208241058311062e0814147831f03fe0a4c0fb830505fe0bf417a82f303be07740ea81d3039607240e081bf036e06d416882cf034a068c1618197031e061c0bf860b04ea102427586088bff001c0098481072a0a2401f82390442086c30382910636083430682fb061a07fc0fb82ff0bfd1836000800b0776078c0ee81d3039206fc0da81ad034a1834139843f0c2209f42fe81528c1b00040058003001e0edc1e283c70c0a05640af8165055605cc0bd81830316064c3068195031a06140be8175055a059c152861304e2054c1e8842308d209ac13c828705320afc178814b0342076c13481d10872071c13e81bd03660b32306c0010016000c00783b7078e18140ac815f02ca066c0d0860d04f2107c235826b050e0bc40ed81d1038e06f40d982cd0c0209f40a984390532052c134460d8002002c001800f076e0ee41e283c705860b040cb81a3031e06ac1678187036609f40bf81bd087210ec21e8177038e09a4135826f055e07440a5816903b60a641788153050e0a84234815b054e09c22fec60502b2057c0b286010bfa06cc0ed81bd03a2071a2ffc0010016000c0078007002600441dd83c5078e11f4240839b072e0e5400b8289047617fc30281590c0e0a440f981fb0612082418b860d044617e4301821f04f20a1c10c831f06320a4c105831106160a3c0fe84c703ea0c0c17e828b05e6126c24c84ef03ba09f413981d3039206fc0da82cf03460b040ca818d030a05f40ba82ad02ce0a9430982710536112c13684b7097a0f5c2ef8593026e04ec099460d8002002c00480150006003c0038013000a00441db83b907760cb41e283c706720d0423e848109ee0e8c1cd8397072a005c144803f047608e4110821b0bee050c0a2833f0666181c148831b045208ac11782310a9a156c1f38415067a0cec306849b087210ec21e843f051609a4135826f04e60c14181814b05320bf40fe81530616184c150820b0626059c0ad8319051e0ab410c8321098e087c149832b052e14dc29a828704f20bcc0ee81d3039206fc0da81ad034a0b0c0cb818f030e05fc0bb82b5055e09d40b48409097213ac15385a504e2038c225842501e6033c2d4460d8002002c00480150006003c003801300220eec1e3848109ee0e6c1cb8395002e0a2401f823b0472088410d85f7028a181c148831b04fa) (ReplayFast.packedGroup 0 0x40058009002a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_5 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_5).2 = 0x11000000100002001000000000200000220000080000000060400800180010260 := by rfl
theorem last_5 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x11000000100002001000000000200000220000080000000060400800180010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_5 ok_5
set_option maxRecDepth 65536 in
private def pr_6 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x6640c88189030209c42ce82a9054e026c0ae816901960a8c15780bb01820a740bb82b70b5209b40bf8409030e09d40c7835706760d140cb855b058602140d28089035a01dc16b854b04fe097c22985be8c1b002400a8003001e001c009800500220f141e38339068211f423f8481093a14742a1852b0a52149c292803504f20a1c14682910bee050c0a2833f0666146430a81590c0e0bd40ef81d5039607040db827d0c1a0b3416881b3034a06f416181c7032e07440c781db030e0bc40bf81e902ee0abc0b4816302ba17ec304815b0c160a2c2eb8301015207ec06583090176031c06482090b520c5c20484d5042e17cc10e851b04e20a940b382ad02ea0ad40be8275030a0d5c19d8345031a156c0ca8085045e0b0404482230652068c03b821f052e0b3c2a5831f075a0b5c12f829304fe13842f5460b8002002c00480150006003c00883b9078a147429282790bee051428c861502b2147c24985a9017604740658131013604bc2f9851b04e20a943098167027a0ab41288175028e05f423a8185031a065416081a3059e06d40df860b02a60a8413783cd07fe183a305c0010016002400a8003001e0ee41e383d50a4e149413c82870c02181c17a81df03aa072c0e081b7035e069c1628199032206240c0860304de167415083cb0536182c136460980120054001800f000e004c00883c5078e11f428e85270a4a09e414385f7028a14640b082a702ce09c4156851b02ea05f40c2818d032a0b040d182cf036a06fc0e481d303ba0bcc0f586110516147c24985f30b5204bc098811c8c0f002400a8007002611fc24085430a5614a41468291007e08e4110821b0636083418681ff03ee07b417f81f5051207f41d3830b052e082c1958319043e0862305c009002a000c00783c70a4e005c143823b0bee182c2c882f508ee114c0ef814703aa09440e5813d0382181c16b815b04fe0a9c1a281690c120abc15b82748c2b000400583b90c0205440aa829f02a6180c13746058002002c00480150006003c0038013000a00441ea83390682127428e852b0a52149c2928017003208ec2fb8143028a0cfc28c83f907be0f9c1f485a7013a042c08d80cb022a04c405980bd01920404093859d079a0ffc21e86030bae0a7428f826d0be616b423b84150b22156c11e805100c201142a883690aad184e000800b00120054001800f000e004c00883b9078e11f423f84810a5614a42938525002e09e4143828d052208ec2fb81450a3209140a4824f0c0e054c14e8155054209b40ac826f07f60a942fe83cd07fe10f40b381b504fa0ab40df81c903a6077417981eb03e607ec1848209062e085c10e86110516147c24986130c1e16b41f883ef01a203cc06f80e30b2212f4229860505ea077c0ea81cb038206dc16b82d104fe06941a282c30b42065c13a818f056a061c0bf46138012005400283390682150c2fb8143028a0cfc26f84150ab608bc1118329043e0a5c18f83ad052518460048015000e004c23f84810a8614ac294828d052200fc11c822104360c6c106830d03fe0c0c18281fd05fa0c2c144820b074e0c6414b82190656087a307c009002a001c0098011093a147429585290bee051428c85a9017604340658115015203ec2eb851f0b59181e000800b00120054001800f00220ee41e385270a4a005c13c8287047617dc0a2860102a2180c137829f0542056414d82a504da059c1fd82ad02ea05f40c2818d032a0b040d1860707960f7c222843b04fa0b3c0da81bf0c160bd40ef81d5039607040db82d705a206941618197031e061c0bf82b50c1a1644229827f068a09d420d86088c1b002400a80070026004424e851d0a5614a42fb81450a3202cc06f80cb01e602a406785d7092616a2305c009002a001c009801108fa11fc240851d0a5614a400b828d052200fc11d82390442086c18d820d061a07fc2fb81450a3207b43028305097a0a2c2c8849301be16a407980ce8c1300040058009002a000c00780070026001400883b7078e0ce41a0847f093a147429585290a4e149400b802b04f20a1c11d85f70286051419f8519081216a405d80cf019603cc05480df01c6175c2c885a50b42127c261825508aa104c30282f503be07540e582dd03820a040db82d706ce0d1c168827f034a0d6c16182bb04ee0cf42ad805100c2011c024855f0ac9181e000800b00120054001800f000e004c00883b7078e0f5424e851d0a5614a42938525002e09e4143823b0bee051428c826b0b3a0a6404d81090296032c08a8269016602e405d810107d610e42eb859104fa124c25e8453059e16a41f8860505ea077c0ea81cb038206dc16b82d104fe06941a282c3032e063c0c3817f056a09d420d85a08c0b002400a8007002611fc240852b0a520a34148803f0472088410d831b041a0c340ff81f703da0bfc0fa828903fa0e341858313051d180e000800b076e0efc1e0826904d60a640a546018002002c1db814f029a052c13583bd04d117fe000800b076e0f641ed826904d60a640a545fd8002002c00480150772149413c82a5054e059c0ad82ad054205d4137817d087a061413e818d059e06540d182c08bf700040058003001e0ee41e281570546056c13782a707a609c22fcc0090006003c0038013078e0f541a0847f0902010c0258549076615fa2fbc141027d) (ReplayFast.packedGroup 6 0x5ac304826d0536183c145861105e607740e981c9037e06d40d681a50586065c0c7818702fe05dc157816902c617f40ae82710bf60f4c14e826f05320a840a5815b04d2058421c816704fa0ab41678175034605f41608185032a0632307c0010016002400a8003001e001c009801107720f141e3851d0a52149c292801704f20a1c11d85f7028a146430382f503be07540e581c1036e147c24d827d05a206941618197031e061c0bf8177055e05a40b1815d0bf60a74301826f0542056c0b082a702ce09c4156851b02ea0ad42f9817d019203740898185019603cc08a818d013a038c08181950b4e0b041f881a3059e0b5c30785a104e9182600480150006003c0038013078a0f1c293852504f20a1c2fb860705ea077c0ea81cb038206dc304827105520574305849b04fa0b440d282c3032e063c0c3817f02ee0abc0b482a70bf6056c309813d0c0a051c128460b8002002c00480150006003c0038013078e11f4293852504f20a1c30a81590516184417981dd03a607240df81b5035a182c0d28439058609a40cb814b031e0a640c3815302fe17f40bb82af02d1182600480150006003c00883c50a52149400b823b0bee051428c851b080a0f5c2cf80b7019a032c079809d01be169c1f7858c8c17002400a8003001e001c00983c5093a14ac2948525002e09e411d861502b209f42eb82cf015204040d180cb022a0b04059810b032a169c0c683ef030a16340be83d702ea09c4156816705491836000800b00120054001800f000e004c00883b9078a0f1c23e847f0902147429585290a4e149413c8287051a0a442fb81450a3218342418499087e0f742ff828b04fa09bc0a9861105420bcc0ad81dd02c2074c0b381c902da06fc0b981b502f60b3c0c181a303160b040c98195057e06340d08185059a05f40d98175056606f40b781c702d207440b182a703b6057413882f10546146c20281e9053a0c0413681fb07ae0c242cf820902520c5c0988217023a087430585a88c1b00040058009002a000c00780070026001400883b707720eec1e283c708fa11fc240852b0a52149c2928279050e0a34148861502b2057c0b2860705ea077c0ea81cb038206dc0d781a7058a06640c88189030205e413982ab056205cc0b5817b0306062c0c982bf034218341fa860904e20a94154816702ba0ab40ba817d030a06340ca82c1034606ac0d981bd038e07440ed82f103d217e413e849b087210ec21e828b04d209ac137830102960a8c0fd82990612054c14e8209054209b418b815b042e0a9c10e81690c160adc15745f98002002c00480150006003c003801307720f1c23f84810a5614a4293852504f20a1c14682910c02181c17a81df03aa072c0e081b705a20b3c0d281b5058606fc0cb81c9031e074c0c381dd02fe0bcc0bb82b503d60abc0f9816903f60a9c2fd830902b6082418b8217043a182c136829b053a0a84301826e8c17002400a8007002600140088339068212042a1852b052217dc0a1833f096e0fdc13a833b0ab608bc1118329043e0a5c10c83a906320c4414746098002002c00480150006003c0038013000a00441db83b9065e0d0c1e283c707aa0ce41a0847d08fe120424e851d0a8614ac29485270a4a005c00c8021005e00c401a803b04f20a1c1468291047617dc0a18145067e1464300860705ea077c0ea81cb038206dc28d840507a60f44137826b0c1209f416881a50586065c0c7818702fe05dc157816902c60574151860b0b3e0f5c136829b053a0a8414c815b029605841348167055a05d415a817d030a06340ca82c103460b3c0da82d7037e07240e982e503ba0bcc0f5861103e60a2c0fd851f061217cc10480c901ba044c18b80cb01e6045404a809f0142028c05680e101c603ec08185ad081616ac123840f0b32096c307827507fa10442d1813d0b6a097c24f84e704a216bc13f814704ca17a426e825908c61624141823d0bf20184028805300b2156c201837f0ae60a4c223831f0aba087c1b5835f044608ac2aa45f98002002c1dc80410a8e17e2307c007002600140088339068211f428e801f006a17dc0a1833f06660d5c19d8243068a156c13f8085092a02242ec807704be152a305c009002a001c0098011093a147429585290bee051428c80b7026a032c09d80a90272175c28f85f28c1300040058009002a000c0078007002600441e283c708fa1474293852504f20a1c2fb81450a32122c247849b08720a2c134861102960bcc14c81dd02a6074c15081c902b606fc0b081b502ce06b415681a502ea0b0c0be8197030a063c0c68187032a05fc1608177056a068c15781ab02d20b540b1815d05460a7413683d707ee167c13a8129068a04c413f812108a6171a306c0010016002400a8003001e001c0098011076e0ee41e283c708fa1474293852504f20a1c2fb8143028a1464306848b091a126c21c843b087a0a2c134826b04de052c14c81530542056c304851b080a184417981dd03a607240df81b5035a06941618197031e061c0bf8177055e05a40b1815d05460a7413683d70b3e04a409a81310276047409c85a909aa17ca308c61103d5182600480150006003c0028011078a0f1c1ea8339068214742938525002e00d413c8287047617dc0a18145067e0ccc28c860705ea077c0ea81cb038206dc0d781a7058a)) (q (ReplayFast.packedGroup 4 0x40058009002a000c007801107720eec1e283c70a4e149413c82870c02181c17a81df03aa072c0e081b7035e069c1628199032206240c081790bee1124225826d04e20a6c2ff8273056205ac154815d054e17ec0ad829d0542180c13745ff8002002c00480150006003c00883b9078a0f1c293852504f20a1c30382f503be07540e581c1036e17dc224844b04da09c421f83dd0bfe09f4137829d05a20a8c0d2815d05860aa40cb816b031e05c40c3817f02ed17de000800b00120054001800f000e004c00283bb078e0ce41a0847f090214ac29485270a4a09e4143828d052217dc0a18145067e183426f8415082e135c2ad8051045e0184111804b043e15fc1d683a705260a2418f831704120c240fd81f305f60bc40ed81d1038e06f40d981ab03460b040ca818d030a05f40ba861502ce05b4156817304e605ec21f818304fa062c166819303420afa30ac0010016000c007801107720f1428e85f7028a1464300861502b20584152815b04e2146c1e985f304de04e4150813b053604d413683d70b3d1836000800b00120054001800f000e004c0028011076e0ee41dd83c5078e11f4293852504f20a1c300861502b2181c17a81df03aa072c0e081b7035e069c1628199032206240c081790c1a0fe41ef848707ce0fa413582730562) (q (ReplayFast.packedGroup 1 0x181c17a81df03aa072c0e081b70bfe09cc3008169055e05dc0bf8187031e065c16181a5035a0b440da827d037e126c0e4828b03a6184417981dc8c03) (ReplayFast.packedGroup 0 0x800b00120054001800f000e004c1dd83c708fa149c2928279050e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_6 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_6).2 = 0x12000000100002001000000000200000210000080000000060400800181010260 := by rfl
theorem last_6 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x12000000100002001000000000200000210000080000000060400800181010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_6 ok_6
set_option maxRecDepth 65536 in
private def pr_7 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x485230029)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_7 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_7).2 = 0x2000000000000000000000000000000020000000000000000000000000000000 := by rfl
theorem last_7 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000000000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_7 ok_7
set_option maxRecDepth 65536 in
private def pr_8 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x10e40e4826903a6052c0ee829903c60a740f482fb04da0c04144842b03f616dc184812b04120c440988317022e085c2c98325097a0a541cc828e8c0f00040058607058610e40cb8269031e052c0c3829902fe054c0bb82a1055e056c0b482a68c0700040058003001e001c009801107760f1c23e847f0bf607fc143860304fa182c14684a1094a09cc145830503da0bd40ef81d5039607040db82d1034a0b0c0cb818f030e05fc0bb82af02d217fc22585f88c1700040058007002600441dd847d09020a5c01f832b043e0864305844b0bfe05a40b7817502fa06140c681950582068c16781b5037e07240e981dd05e607ac30782910632082c18581fd03ea0c0c0f6828b05ea12640ef827303aa0abc0e58177038205fc0db818705a2063c0d282c3032d183e000800b000e004c1dd847d0bf607fc26584cf04e60a2c157830502ee07b40bf82f5030e077c0c781d5032e072c16181c1034a06dc168460b80120054001800f000e004c00883d508fa120414b803f0656087c10c85f7028a10d421b85fb03fe17e42ff859d02d2026c093816f019604c40ba80bb017a02fc063811b02fa16ec2db8185031a065416081a3059e06d40df81c903a6077417981eb0c1a0a2c182830305fa07f4144830b0416084418c8217063e0a4419285150a2e14ac305829508ba0e742f682928c1b001c0098005002217dc0a284370962129424c85a908520f9c2d345f9802a000c007801300220f142fb8145086a10dc21684050b6e02fc07380cb01e6026c05780cd019e03442cf851b0c1617c428585f88c17005400980110bee051421a84370a2a144c2d646038002002c00a8003001e001c009801107760f1423e847f09020a5c01f832b043e08642fb8145086a10dc24d84a3099a10fc145828d052209cc18c820b061607f418181eb05e607740e981c9037e06d40d681a50586065c0c7818702fe05dc15781690bfe112c21684050b6e02fc07380cb01e602bc06685f10a36167a300c00100160054001800f000e004c002801107720eec1e2847d08fe120414b803f0656087c10c85f70286051421a84370bf607fc204849307ea12a424183e5080e0a2c139830503da1804245848d091e128c2668439087a0a34148826904de181418c814b03be082c14c81d50616054c0e581fd05420704181815b036e07ac0d781a70c0609c4216842308d216dc05f80e7019603cc05780cd0be2146c2cf4603802a000c0078011078e17dc0a28435086e0a9c0b482af02ee05fc0c3818f032e06740d181ab036606f40e381d103b6180c143850108d609e416282c3033206940c881ad03120b5c0c08179056e0ac413a816b068a0aa413f815d05460a74136842b08a616dc2e380e701e6034a301c009002a003c0088297007e0cac10f85f7028a10d421b82f105e607a417d81dd06020a240e981fb03920c240df8209062206d416a8317035a085c18f81a5064a067c161819904f2064427e8525031216ec14a8181021e0e641ce82b7022a0a3c149827501fa0d1413f84bf09da13842e046018002002c00480150006003c003801307720f1423f849d04fa17f41378601051a180c138860503be07540e581c1036e0b440d286070c12175c28782790bfe0b0c0b48197055e063c0bb818702fd182600a8003001e00441ea85f7028a10d421b80a90202032c08a80bf021216ec27e859c8c0f002400a8003001e001c0098011093a17dc0a28435086e144423585d704f202a416180cb032e02fc0c785b7030e10ac0bf826d02ee0a6c15782a102d20a9c0ad460580120054001800f000e004c1e38481052e00fc195821f0432079417a81eb050e0c0c28881fd05220c2c18c820a8c07002c001800f00220f1c00b801b001a0a5c11d85f70286051421a8437085a108c23485b704f20a1c05f810f02560bd406581150262077c04980f7022e07542c385970396103c22b823f078607042c681b704da0b4414d81a505420b0c0ad819702c2063c0b38187055a05fc0ba82b502fa09d40c28357031a065415d82c104ee068c19b8335059e06d40df81c903a6077417582f3050a07ac1bc83030ab207f4116830b0652082c10e8217042118060058009002a000c0078007002600441e38481002e006c0068297047617dc0a18145086a10dc282850309a20a1c13c829105ea077c0ea81cb038206dc16881a50586065c0c7818702fe05dc15781690bfe10b42db80bf021e04ac06581150262024c07b81170b0e165c2078457047e0f0c2c6826d05360a840ad816102ce0ab40ba82b502fa09d40c28357031a065415d82c104ee068c19b8335059e06d40df81c903a6077417582f3050a07ac1bc83030ab207f411682030652082410e8217062d17fe001800f00220f141ea85f7028a10d421b82710b3a0a9c04d815b01960a8405f829b0b6e10ac13645fd8002002c001800f00220f141e38017047617dc0a28435086e0f3c1e9842108ce0efc1388279050e09a417a814b03be0a640ea81cb038206dc16881a50586065c0c7818702fe05dc1578169054e056c0ab829d04da10ac2db8597021e045407b45fb800e004c23f8481052e00fc195821f0432084c1068205061a082c146831909a20a422fcc015002600442fb8145086e141c2fc844b0b5117e600480150006003c1ea85050a0616722fbc141027d) (ReplayFast.packedGroup 6 0x8241888317051e085c1bb8371071e0dd410e857d046e0ca2303c009002a000c00783c7052e00fc19585fb033a0b0c0d18279059e149423581b5050e06fc0e481d303ba0bcc0f582fd03e60a240fd830904120c4418b828f042e0e6419282948c1b002400a8003001e0f1c14b803f065617ec30481e505ea07ac17e828703e60a2429381fb061208241888317051e085c1cc8325052917fe000800b001e0edc1dc85ff04de18341e4826b0c0605322ffc00100160edc1e085fd04d51836000800b0006003c00883b7078a0f1c2fb8145086a10dc304860d04d60f7c1e8841f08ca0ef42d4827104f20a1c13480cf05ea052c07981df029e039c0ea85b7039610ac0e0826d036e0a6c16882a1034a056c16182a7032e05a40c782af030e05fc0bb460d8002002c001800f00220f142fb8145086a10dc0a685fd0c060f7c1e8841f077a16a4138827904d2033c162814b01e6066414c80e7032216dc0c4842b030209b40bc829d05620a8c0b582a902b917f6005800f0c120f342fe460983da17ee003801308fa11fc2408297007e0cac10f82190bf607fc0fa830503fa0a2c25284cf051a0a4418583190415180e000800b00120054001800f000e004c00883b907760f141e383d508fa11fc240849d002e006414b803f04760cac10f82190bee051421a843704de180c27e85250a1e140c235842309f216ec148828d050e182413880bf01ce043c0958319019603cc08a81310416025c06780d701f2045c18581fd03ea07b417a81df03aa072c0e0860d0b5212c4145830303d60bcc0ee81d3039206fc0da81ad034a067c0cc8191031206040bc85ff04e6175c303843904da09a4215814b0b26163414c845308aa08f40a9858b05420fb40ad82a702d20abc0bb82b702fe061c0c78197033a068c0d582d504fe0d142d082748bff00040058013002e08ec2fb8145086a121421f83d904fa09a4167814b03460a640ce8153032e0a840c7815b030e0a9c0bf816902ee05bc0b88175056a05ac0be82a9030a05740c682a3032a0a740cd826d034210ac166859305aa114c13f83450b4209d2306c0010016001c0098005002211f422484a704da0a6c150815b054e05a4306828b060607ac17981dd03a607240df81b5035a06940cf8199032206240c081790c0e10fc1ec827d04d20b3c0a581a30532067414e81970546063c0ae8187055205fc0b5817702e1181e000800b000e004c1dd849d04e6175c158843902d609a4154814b02ba0a64151829c8c1b00040058009000e004c1dd847d052e00fc195821f0bee051424d849904fa09cc157817702fe061c0c78197033a068c16781b505ae06fc0e481d305ca077417981eb05fa07cc14481fb061208241888317042e0c7c10e832506520a5411983a507420e641ce860d051e0a4c27884ef0bb1180e000800b00120054001800f000e004c002801107760f1423e847f0902127401b8297007e0cac10f82190bee051421a843704f2180c29385110a0a11a4148828d04e20c64105830b03fa07d40f681e703c2075c0e681c30c0e1124253826d05360a840ad82a702d217fc13982af02ee05fc0c3818f032e0b0c0d285f9036e0b640e081cb03aa0b9c0ef81e50c0a07ac17e828b03e60a240fd830904120c4418b8217063e08741928329052a08cc1d283a107320e74147829309e213bc30585bb0c1a176406180d7019603cc05580ef0bbe178c2608261096a176a306c001065e0d0c24a849704fe0a0c1a885728c17001c009847d01ce04ac079813101ae048c2ec84510bbd17e6000800b035e0b440d3827d058a10e40cc82690322052c0c4829903020a740bc82a3056205740b582a88bff00040058007002611f424c843f07b20a2c13e82690c0a052c0ef829903aa0a740e582a3038205740db82a905a205ac0d28171058605dc0cb817f031e061a303c0010016001c009847d052e00fc1958607093210fc1ec828b04fa09a418186050296077c14c81d502a6072c15081c102b606dc15382d102d206940b782c302ea065c0be818f030a061c0c6817f032a05dc1608171034605ac16782a9036a05740df82a303920a740e9826d03ba17fc0f181e905f60c0414481fb061208241888317051e085c1cc83250529181e000800b000e004c1dd847d04e6181c0d285f905160c0c30281df03aa072c0e081b7035e182c0d382a3058a05740cc82a9032205ac0c482b1030205e22fcc0010012001c0098011065e0d0c23e8031052e00fc195821f0bee051421a84370962126c13e82d1036e07040e581d505ce077c0f281eb05fa07cc14481fb061208241888317042e0c7c10e832506520a5411983a507420e641ce828f052613c427785f90b76183406580c3018e17642f5849704b615cc141460d800e004c24e8037013a02ac30680cf01e603bc2f185df04c212d426085da8bf3001400885f7028a10dc05f80e70256032c0798131013a033c09185a90bc60f9c25985a68bff004400b823b0bee051421a8437085612f42db8593025604c408b4607800a004400b823b0bee051421a84370586181c0cb84b1031e061c0bf8177055e05a4153815b05420a6c136842b0b6e02fc073812b019603cc098809d019e045c2d4858d07ce0fbc2d3460b8002002c0088017052e00fc11d832b0bee051421a8437035a0b440da827d037e)) (q (ReplayFast.packedGroup 5 0x18242ff828b09760fcc2198431085e04f41368251028e1834135814d053605540ac860704fa128c21c843d087e0a34134826f04e61814307814b03be0a640ea829d03960a8c0e0815d036e058c0b482af02ee05fc0c3818f032e17e413c846b08460a1c13882f3055207740b581d3056207240bc81bf030206d40c481ad032206940cf81988bf3000c00783c5078e0b0c0d281ad0bf206d413881bf08d2072414381d305e60772303c0010016000c00783b907760f14303826f07a60f741df827104e609a4152814b02ce0a642fd829d02b6055a303c0010016000c007800700260eec1e283c708fa11fc2408297007e0cac10f82190c1217fc14582a102b605840b385fb04e6128426583d9051a0a4413486050c1e0c640a581df0532075414e81cb054607040ae81b702c60b440b481a502de181c0ba819702fa063c0c28187031a05fc0ca817702e205ac1548271084611a413c828705820bcc0d181dd059e074c0da81c9037d17ee00480150006003c0038013078e11f423f8481052e00fc195821f043217ec2ff828b055a05d40be8185031a0654308828d0a52141428184d1050e09e414882c10632068c16781b5037e07240e981dd05e607ac17e8303051207f4101820906220c5c147821707320c9414a4611800e004c23e8481052e00fc195821f043218242ff828b0c0a077c0ea81cb038206dc16881a50c1e184414883190c0e065c0c7818702fe05dc30582af02d1184600480150006003c1e385110a1e0a1c13c82f3058207740d181d3059e07240df81b48c1f002400a8007002611f42408297007e0cac10f8219042617ec2ff828b03d60bf4181828903fa0c2c105831304220c64147821705220e64192852b05291836000800b0006003c1dc83bb078a0f1c30483d1083e11941e083db08760ef41388279050e09bc139827d04d20bd40a581df029e075414d81cb054207040ad81b7054e0b440b481a5055e0b0c0bb819702fe063c0c345ff8002002c0038013000a00441db83b9077611fc2408297007e0cac10f82190bee051430481e703c2075c0e681c3037212c425284cf09361264249828d052209f4139831905a6069c2ff84bb07e610cc218842f027a09b412881470c1a077c0ea81cb038206dc16881a50c0e065c0c7818702fe05dc15781690c16056c0ab829d0c1e09ac1e083bd04de09a4150814b0536053a307c00100160ee40a682990536052c1508269077e09ba305c003001e00141e283c7052e17ec0b082a702ce09c4156842308d205d415a8279050e05f413a8185031a065416081a3059e06d40df81c903a6077417981eb05fa07cc14481fb0612) (q (ReplayFast.packedGroup 2 0xeec30485ff04fa17dc135814d0c060f742fe82728bef002c0078011002e08ec2fb8145086a10dc30483c907961834136842b0b6e16340958131022d180e30486010c0517fe000800b076e182421d843d04d6053430086028c1300040058003001e001c009800500220edc1dc83bb078a0f1c23e847f0bee) (ReplayFast.packedGroup 0 0x800b076e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_8 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_8).2 = 0x14000000100002002000000000200000240000080000000050400800081010260 := by rfl
theorem last_8 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x14000000100002002000000000200000240000080000000050400800081010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_8 ok_8
set_option maxRecDepth 65536 in
private def pr_9 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xb3c0da81bf0392074c0ee860b0a4a11ac14a8287064e0bcc10c81eb063207cc10581fb06160c240fe8209062207d418b82fd063e0a241d783ab05260a3c27884ef0bbe11442ec460b80120054001800f000e004c1ea847d08fe13dc01f82390bf60a342ff814504f216741618527034a0a541688327036e08640e083190396082c0ea830b03be07f40f281f503d60bf40f9828903f60ebc1d5830904120c4418b828f063e0a4c27884ef0bbe11442ec460980120054001800f07aa1444287859c8c0700040058009002a000c0078007002600441dd83c708fa11fc24e84f704e200fc11c85fd0bf60a342ff8145086e180c136829b0542056c153816902de05d40be8185031a065430283df083e11941ed843b04f20a1c139827d055e05dc0bf8187031e065c16181a505a206dc0e081cb03aa077c17a81ed0bf216a4249828b0bae0c1429581ff052a0c34193820d0432084a2fcc009002a001c009801108fa11fc27b803f047217ec146851d09620a541458327060a08640ff8213041a0c32302c0010016002400a8003001e001c0098011076e0f5423e847f090213dc01f82390bf60a342ff8145086e09ac30282790b3a0b0428085270a2213fc0d1829505220c9c10c831904160c2c0fe81f503da079c0f081d7039a070c0dc8607036a06fc0e481d303ba078c0f485f904fa0b4c0d382c5033206440c481810c12120c24384990b520a2c263830306020bec0fd828906120eac188828e8c13000400580070026001400883bb093a005c11d85fb0bfe051421a843704e6175c15784b1092605dc15b85a902fe0f9c0c385a7031e09141f8819702920b0c12781a50b860b4424a82d904fe0d142d082748bf3002c00480070026004423e847f07160ecc01585fb051a122c24d828b06060c040f582fb03f6079414485f90612077c1d5822306220754118828f03960b7426381c10b8e0b5c12a84c1097e09fc140834706b615a2303c00100160eec0d682cf034a09f4161843f032e09cc0c782af030e05fc0bb460580120054001800f000e004c00883c708fe120427b803f047217ec14685ff028a10dc292850f08d613e414a8291050e0c9c10c831904160c2c0fe85f70962124c2d445f78002002c003801308fa127413885fb05160c0c0f582f303ba074c0e481bf036a06b40d2819f033206440c4818102f217dc0b582a902ba0a8c14e8299029609a41ec84390bad17de000800b077605c4158817704e605fc21f818704fa063c167819703460672301c0010016002400a8003001e001c009800500220edc1dd83c708fa11fc24084f7002e0064138803f047608e42fd828d0bfe051421a85930b1a1154229823d079609ac301851d095212c425682950516051c1938251043204f41f583ed04d2052c14c81530542056c153816902de05d40be8185031a06540cd81a10bee143c2358291050e0c64105830b03fa0c0c0f582f303ba074c0e481bf036a06b40d2819f033206440c481810c0a09f421f8273055e05dc15b817f030e063c0cb819d034606ac16a827f068a168413a4605802e08ec2ff8145086a0b3416782d5034609fc0ce8345032e16840c78275030e05fc15a45f78002002c00480150006003c003801307760f5423f8481002e08ec2fd828d0bfe051421a82790b3a0b0428881a305220c64105830b03fa0c0c0f581e503be07540e581c1036e06bc0d382c5033206440c481810bee0abc139843f04fa0b3c16882d7034a09fc1618345032e16840c78275030e05fc15a45f7802e08ec2ff8145086a05dc15b817f030e063c0cb82c3034a06b416b827f068a168413a46038002002c00a800f000a00442fd85ff0286051421a84370c060f641f583c30bee101c2d484f907ce169a301c00b00120054001800f000e004c00883d5093a0ed400b801b004200cc006823b0bfe050c0a28435086e162c122842707da0fbc0a485a9049e103424184070b0e165c2cd848b091e1334230823f0b86165412e8501048e16742d885250bd2138c2e846018016003c00b823b0bfe051421a83cd079e165a2ffc141027d17ee000800b00120054001800f000e004c00883b707720eec1e3847d090213dc138803f0472088410d85fd02a2142c28685290a0a140c26884a30942129414a828704f20a4413e827305160c9c18d8219041a17ec18c81ff060a07b417a81df03aa072c0e081b705a206941618197031e061c0bf8177055e05a4153815b02ae17fc135860104da1124215842f0c060bcc0ee81d3039206fc0da82cf03460b040ca818d030a05f40ba82ad02ce0a940ac8155053e054c1378299077e052c1344603802e08ec0f582fd06060a240fe83ab04060c4414784bd0bc2164c09b813b02651806000800b077217f414d829d05420a64137814b077e09a22ffc0010016003c00883b9002e09c411d85fd02a20f241e583c104de0a7c150815905360a941368167085610bc156858d02ea04cc0be813b030a04dc0c681950582068c16781b5037e07240e981dd05e607ac17e8303051207f41d5820306220a3c25e85e08bfb000400583b7029e05340a5826b077a09a22fdc007002611fc2408205061a082c146831909a20a422fcc009002a001c009847f090213dc29385110a0a0a54148828d064a0c2410b8317041117de00b823b0b6e165c087811501ed) (ReplayFast.packedGroup 6 0x7b417f81f5051207f41d5830b06260a3a302c009002a000c007800700260f1c23f84f7007e08e42fd828d0a4a11ac14a8287064e0bcc10c81eb063207cc10581fb06160c240fe831103ea0a3c17e83ab0511181e00480150006003c0038013078e11fc24084f7007e08e42fd828d0c26083418681ff060a07b430382790a4a143c235829505220a1c19382f1043207a418c8301041607ec185830903fa0c44181828f05f60eac144460780120054001800f000e004c1e3847f090213dc01f82390bf60a341618607034a06d40df81c903a607740f181e9060207ec184860504fa13343018291050e149c14a832704320c64105831106160a3c0fe83ab06060bec144460580120054001800f000e004c1e3847f090213dc01f82390bf60a341688619036e0a540e08327039608640ea81df03ca0bd40f58287060614440fe829106160c6410546118006003c0038013078e11f423f85fb051a184c106830d03fe07dc0f78611050e0bdc0f081d7039a070c0dc860504f20b0c0d286170516180c182827d03da0b4417a81b703be07040ea81ca8c2f00040058007002600441dd847f090209c42fd828d0bfe051425884cf09361264249829104fa09cc16982d1034e06dc16281c10332072c0c881d50312077c0c082f502f207b415881f502d607f4154830b02ba185c15183bf053a09a414c814a8c0b002400a8003001e001c0098005002212042ff8145086a10dc27e850f084216ec14880bf01ce043c09580cb01e60454098809b013a02a406780d301ae03e409186050bee0f94253849b0c151846001800f08d6184413c461980120054001800f078e149c292828704f20bd416181df034a075416881cb038206da30bc009002a000c007800700260f1c1ea847f09ee00fc11c82210bf60a342ff81450c26083418681ff03ee07bc1058313063208641908327052a149c292851f050e09e42ce82f70586026c0f081a50196075c16880b9039a06dc0e181c103720b640e582d303aa069c0ef82c505ea066417f8191051206241d783ab03020a4c14782b709de183c306834504fd1856000800b0006003c003801300220f1c23e847f090200fc11c82210bf60a342ff8145086e184c106830d03fe07dc0f783c907be107c232843b04f20a1c13e82c305ee06940f082d103ae06dc0e681c10386072c0dc82d903aa0b4c0ef81a705ea0b140f682ff033207d42fc8305051206440fe828b075e0eac0c4830b099e124c0c0820b06260a4415b828f063212ec19085a90526033c27884ef01e6183c071827f068a1832309c009002a001c009848109ee00fc11c82210436084c18d821905220c9c29582948c13000400583b707720eec138860904d60f041ed826f04e60a84157815b02d20a9a304c00100160ee41dd82710c1209bc1ee83bf04e609a4157814b02d20a64153829d02b6055a304c271054218240ad8169054d180e000800b000e004c1db83b908fe120401f82390442086c2fd828d099a10ec21e829104d609bc18d8603041a05e4186818103fe0624182819103da066417a82c503be069c0ea81af039607040db46118002002c00480150006003c0038013076e0ee423e847f090213dc138803f047217ec14685270a22119c2328295052209bc1358327054208640ad8319054e082c0b4830b03fa07d40f681e703c2075c0e681c3037218240bb817f030e063c0cb82c3034a184413e849b0c060a2c0bc8303030207ac0c481e50322077c0cc81d5058a072c0d381c1036e06ba308c0070026004423e847f093a0e2c2fd828d0bfe051421a843705a60b440d381b705b20b140e08199039606440ea818903be06040f282b703d60bf40f98303051207ec14583af07560c24258849304120c4418b828f063e0a4c27884ef0c1e09fc1a2860d017203e406581150156043c08885bb0bbe178c25a84c10bb5183e003801308fa12fc24a85df0bb203bc07980d68c1b005c11d85ff028a10d42d282748c13000400583bb04e205c4157816b04e60aa41ec815d04d20a8c0a5829d0531180e000800b077609c421c843f04d209cc0a582b1053205ac14e82a902ba0a8a300c0010016002400a8003001e001c009800500220edc1dc83bb07aa11f423f848109ee09c401f82390bfa17ec14685ff028a10d421b85b7017e039c087812b019603cc08a81310126025c04c809b013a028405480ad019e034c06a80d701ee03e408b81230c0209bc301844907ca129c1e4826d04d60a6c150815b054e05a430482910c16126c21c843f051617dc134827304f216740a5852705320a5414e8327054608640ae83190552082c0b5830b056207f40bc8303030207ac0c481e50322077c0cc81d5058a072c0d381c1036e06ba305c0010016002400a8003001e001c00983d508fa11fc27b8271007e08e42fd828d04fa182c24c83d9051609a40a58299053a0a8c0ae82a902d605c40bb817f030e063c0cb85f704f216741618527034a0a541688327036e08640e083190396082c0ea830b03be07f40f2830303d517de00480150006003c0038013078e11fc27b803f047217ec146852508d60a5414383270bee08640fe831904160c2a305c0010016002400a8003001e001c00983bb078e11f423f849d09ee00fc11c85fb051a17fc0a282730bae0abc0bb817f030e063c0cb819d0346)) (q (ReplayFast.packedGroup 3 0xadc0fe828b075e0c2c267849304160a4418c8321052613c427785ad0c1e034413f80f3068a038c3064601802210ac21786008c2b00040058009002a001c0098011076e11f423f848109ee09c401f82390bfa17ec146829b0c120a840bb815b02fe0a9c0c38169031e05bc0cb8175033a05f40d18185035606340d98195037a071c0e881db0c2a09ac30884bb0c0e0a2c267849b052209f416781b5037e07240e981dd0c0a09e416181a505a206dc0e081cb03aa077c0f281eb03e607ec18486030c320a5419382190632082c188830b051e07f41d581f505fa0a22301c007002611fc2fd828d0c26083418681ff03ee) (q (ReplayFast.packedGroup 2 0x17f42fd828d0bfe051421a84370c26083418681ff03ee07bc300826d05361854304826f02ee0f341ff842108ce10f40bf8279050e09f40c382f7031e07840cb81d7058607340d281c305a206e416c81b705a607040d381cb058a07540cc81df03220bd40c481ed05fe180c0c081f50bf20c1414482630976) (ReplayFast.packedGroup 0 0x40058003001e001c009801107720f1c23e847f090200e401f82390442))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_9 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_9).2 = 0x14000000100002002000000001200000280000080000000050400800091010260 := by rfl
theorem last_9 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x14000000100002002000000001200000280000080000000050400800091010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_9 ok_9
set_option maxRecDepth 65536 in
private def pr_10 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x183c5001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_10 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_10).2 = 0xa0000000 := by rfl
theorem last_10 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0xa0000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_10 ok_10
set_option maxRecDepth 65536 in
private def pr_11 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x54001800f000e004c00883b707720f1c1ea838908fa13dc22583d307a2108c234842d04d609bc13c8287007e08e4110851b0b3e02dc0668135019603cc09d80a301ce04e42dc85f30b66148428f840f051609a40a58299053a0a8c0ae816302d205bc0ba817d030a06340ca82c1034606ac0d981bd038e07440ed82f103d20c040fd83090c1a0a3c1d883ab05260a2419082fb06320c0c105830b03f9183601f823904420c4c188830b063207f4190830305260bec1d782888bfb0044225842d01c217f4079851b019a167a305c00b002a000c007800700260f541c483d307a2108c216800d0a2a133426585130b5a02f406880cb01e6024c05180e70b0e16e420785b28c0f002c001800f07aa0e241e983d1084610b400680b7019a032c0798093014602bc07386030c0a16e42c3840f0b6517f600a8003001e004c2118469016a038406580f3015e03442f885150a2616b22fbc0010016002400a8003001e001c0098011076e0ee41dd83c708fa13dc22583d307a2108c234842d002e006c135826f04f20a1c0a6803f047608e42fb823f0bfe04fc1228145086a10dc2028597016a038407b80cb01e6045405780cd021e167c2db851b097610c421782950c0609b4193827305360864150821302b608340b08167055a05d40be8185031a065416081a30c0a09f416781b5037e07240e981dd05e607ac0f981fb040217f414783ab05120bf42fd81ff060a0a2c25284cf0be117ee003801308fe1204102830d04160a3418c84d1052117f6001800f000e004c1e3847d08fe108c2348279050e0c4c18782050bfa07fc10b8325044608ac2fd835704ea0ad40bf8187031e065c16181a505a206dc0e081cb03aa077c17a81ed03ea0c140fe828b061612941464605802a000c00780070026108c23484a3099a17c22ffc00f002210b400b823b027a050421985f9028a11b421a84370b2e16dc07b8115021d17de0048003001e00141ea838907661524021806d0102023c112806100ea02240488223009a013c029805500ae016402d805d00be018c032807d00fe022c046821f043217dc2fd85ff048a0ccc0a181408bef00040058009002a000c007800700220edc1dc83bb078e13dc1da83b308960f4c1e8842308d210b400b801d004a00ac135826f04f20a1c0a6823b06ae0d641b1835f0482151412585f704aa0d2c3028607028e182409e81410bf218040a2851b08da10d421b82950b6e0c9405f810f0256085c06581150262084405780f701f2045c10586030b2e164c102827308c209b40ff8575053607dc14282a103de056c17b816105da059c0ea82ad039607040db81af034e0b140cc819103120604305827508121682305c0010016000c00783b707720f4c1e8826b04de0ad415b817f055e061c0b4818f02c60af40ae82770546103c14e82690532052a304c251027d181e0048015002213dc225842d002e00f411d834f06de093c2c0814904ce04fc0a28435086e10142db80e7021e03cc08a80cd01ee03fc2cf859b0b2e11ec23085ce8c0b00040058009002a000c0078007002600441db83b9078e11fc24084f707a60f44211846904d609bc13c8287029a12ec2198431085e04f413a826d027e094414d814705420d3c1b7815b05120a3c0b0816702da0acc0be8185031a065416081a3035606cc0de81c703a2076c17882fb03e607ec100830f0bfa085c19282950a5614a4148828d06320c4418445fd800e004c23f848104220c5c18882910612134414645f78002002c0048003001e001c009800500220edc1968343078e0e2423f838b0766112c2168017005200c4019823b0aba096c300813d027e09440a28147086a10dc202859b01c203dc0798115019a043c2cf85b704ba11d41f9855707c6158c2b082530ad118060078011085a005c11d8433048a17e40a0846d028a10d421b859b0b6e03dc08a810e8bff00040058009002a000c007800500220eec1e38389071613dc1d98469085a005c0128031006600e401e8287047617ec21982450bf205040a4825d0a3611ec2368143028a093c14a8435086e0c942db8217017e043c095821101960454098820b015e03dc07f8117040a166c2cb81ff04b611840fb81ef05ee17fc30182730c02092c2fb85fd0b9e15e4133858104c60db42be83e30a9d18060048015000a00441c4838b09ee0ecc00b801f0476151419882430a9e0f8c30085790c0a0dc41c085808c0b002400a838b09ee00e42a5837d0b02098c2be46018002002c0048003001e001c0098011076e0ee41978343078e12041da83b308960f4c1e88423085a005c015802d04d609bc13c814d0476095430085930a9609b4201829b0ae60a84141815b02c2059c156817502fa06140c681950582068c0d581b3037a071c1718605050a15dc12b856c8c0b000c007800700260f1c23e8469050e0bb417582e505ea07240f681bf060a06d414582cf093609f2301c0150006003c0038013084611a425084cb0be11806004800707160ecc014836506e215ac12985668bff00040058003001e001c00983b7078e11fc013824d0abd17f6004801509ee0ecc2fb8373070615e42c045fb800a00441c4838b0aa60f842aa45f98022112c2168433048a05040a28435086e10142db859f01ce03cc06645f78012001c009849d07160ed41b083490af5) (q (ReplayFast.packedGroup 5 0x53401f823b047217dc1a3823d0c1204f40a085ff086617e4300814508c2117c28d8437052a16dc19380bf0256086406581310426024c05280a7015e045c10685d50c0618142c685fb04e609f42c3826d03fe110c14d82a102b605840b382ad02ea05f40c2818d032a0b040d182cf036a06fc2fe850d094a142414585cb060a0a040f682dd05ea077c0ea45fd8002002c00480150006003c0038013000a00441db83b907760f1c23e847f09ee112c1e983d1084611a42168017003209ac1378279050e053401f823b047217dc1a3823d0c1204f40a085ff086617e4300814508b6117c28d8437052a16dc19380bf01ce04ac10c80cb01e604c410980af01a2045c091820d0c0618142c685fb04e609f413681ff05360a840ad816102ce0ab40ba817d030a06340ca82c103460b3c0da81bf0392074c0ee82f303d60a342f88515099e144c14585ad060a0c0c25481ed05fa07f417a82890616077c1d5831303aa0a3c16e8281099213042f046098002002c00480150006003c003801300220edc1dc83bb078e0f5423e84f70766112c1e983d1084611a4216801700320034135826f04f20a1c0a6803f047608e42fb8347047a04fc1228609028a051c21a8437080a17f42db80bf01ce043c09580cb01e604540988093014a029c05780cd01ee045c2cf859b0b2e163428d847508ee118413682950c0618142ea829b064e09cc13e858705420864221815b042617240b0820d0502059c2fd82ad03fe05d40be8185031a065416081a3059e06d40df82dd03aa077c17a81ed060a0a2c25284cf0be117f6000800b00120054001800f000e004c0028011076e0ee41dd83c708fa120427b83d307a2108c234826b04de09e4143814d007e08e4110821b09760fd4255842f04da0a6c150815b02c2059c2fe852909a2128c25084a5052a0a4413e827305160c9c18d82ad043208340ba83190bf605f40ff8185060a06340ca82c103460b3c0da81bf0392074c0ee82f303d60bf4181828903fa0eac1018311051d17f6000800b00120054001800f000e004c00883b707720eec1e383d5071211fc240849d071613dc1d9844b07a60f442118469085a005c00c826b04de09e4143803f047608e4110821b0bee0d1c11e828d0bfa166c2cb84610c160a4418d860d052a181c2f883270b3e02bc06d821908ea11dc06580f3063202fc07280e901d603b410585b90baa177418585b30b9a07f4207828103ea09a40f6814b05ea0a640ef829d03aa0a8c16e815d037e058c0da8169035a05bc0d28175058605f40cb8185031e06340c3819502fe0b040bb81a3055e0b3c139843f04f91836000800b0012) (ReplayFast.packedGroup 1 0x10016002400a8003001e001c0098011076e0ee41dd83c707aa11f427b83b308960f4c1e8842308d210b400b8019001a09ac1378279050e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_11 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_11).2 = 0x14000000100002002000000002200000280000080000000050400800191010260 := by rfl
theorem last_11 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x14000000100002002000000002200000280000080000000050400800191010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_11 ok_11
set_option maxRecDepth 65536 in
private def pr_12 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x183c5001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_12 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_12).2 = 0xa0000000 := by rfl
theorem last_12 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0xa0000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_12 ok_12
set_option maxRecDepth 65536 in
private def pr_13 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x12042a1853d0a7214dc29a8279050e0a34148803f0472088410d831b041a0c340ff81f70bee051421a84370b52033c07980e701de16ec2db853b085609b414d82a102b60a9c0b482af02ee05fc0c3818f032e0b0c0d282d1036e07040e581d503be0bd40f682ff03ea0a240fe830b04160c4c18c821906420c9c14a8399073a0a3c14984ef0bc517fe0058009001e001400885f70286051421a8437027a0524219852d049e16ec05f80e7021e04ac06580f3022a04c404980990136027c05080a7015202c406680cf01a2034c06c80f701fe045c09185ff0c120e941d183a1070e181c1e486008c0f00040058009002a000c0078007002600441db83b907aa150c29e801700360084018823b0bee051421a843704d60534303844b085a0f4c2fc859b0b2e09bc23d825b08c208fc3028483090a122424c83d90b5a16542f384f5048e16c2302c0010016002400a8003001e001c009801107760cbc1a183c708fa11fc240849d0a7a14e429b8535005609e4143828d052200fc11c822104360c6c106830d03fe09cc302828b0bae0c1421c81ed04d20bd40a5829902a60a840ad816102ce0ab40ba817d030a06340ca82c1034606ac0d981bd038e07440ed82f103d20c040fd83090bfa0b8c141857300ce08cc03a822300e6087c10c831904160c4418581fd060607ac17d82f305120ba41cc8285051e0d54263852f0bc209542bc45fd80120054001800f000e004c00883c707aa11fc240853d0a7214dc143828d052200fc11c822104360c6c0ee82eb05e60a140f582fd06060a240fe8399073a0d54185820b06260c641478321098e14bc2f185e1052613cc26085d30be918160008009002a000c007800700260014008832f06860f1c23f84810a7a14e429b8535002e009413c8287051a0a4401f823b0472088410d831b041a0c340ff81f70bee051421b84b10936124c2d4827d0c0a0fbc1f385cf0b1a092c136829b0542056c0b08167055a05d40be8185031a065416081a3059e06d40df81c90bfa15cc14182e503be0bd40f682ff03ea0a240fe839d06160a4c1058321063117f60008005065a005c11d85f702860ccc033807b00ea022403580830a8a0cc42a646078002002c00480150006003c0038013065e0d0c1e383d508fe120424e853d0a7214dc29a801700620a1c1468291007e08ec11c822104360c6c106830d03fe07dc0f782f703c217dc0a284350b3a180c1e783dd087a17ec0db85990bae13640e0825b0396075417381df05060bd42b981ed046607d411181fd043e0c2c10c831904151826000800b00120054001800f000e004c00883b7078e11fc24085430a7a14e429b8287051a0a4401f8239052a15fc193804b00d2021c10c806100ea022418c804d009e016402d805f00de01e4105830b03fa07d40f682f503be07540e581c1036e182422583c90c0609aa304c0010016002400a8003001e001c0098011076e0ee41ea85430a7a005c00d8021006200cc11d85f70286051421a84370c0209ac0a681510c0610b41e985f90b36165c137825d08f6096c230823f053e05640af81650c12120c242848909320f642d6859509a6091c2f384f50b611826000800b00120054001800f000e004c002801107720eec1978343078e11f4240849d0a7a14e429b8535007a09e414385f7028a09cc155817302f6060c0c58193057e06840d481b103760714304826709c2181c2c18585092612a41c7828b0bae17f4181849106aa07ac142856f05e615c417482e1050518260058009002a000c0078007002600141e3847d0a6e14d400b801f004a003413c8287047617dc0a183330b9e092c2a283570662090c304826d05360a840ad816102ce0ab40ba817d030a06340ca82c1034606ac0d981bd038e07440ed82f103d2182c145849b04fa161c168840f034a0b0c15d8277066e0cd42ac837b0a95182e0008009002a000c007800700260cbc1a183c708fe120429e85390a6e0a1c14682910bee050c181830103d607ec179830903ba0824171831705060c7c2b983850525182600b823b08a6164a303c0010016002400a8003001e001c00983b9065e0d0c1e3847d090214dc01e828704ce160c2c2838f0af20d5414286050922126c2b7828b0ae20c0c14181eb05c20bcc17446058016002400a80070026004424e853d0a7214d400685f70286051421a84370bae161c278840f0b5a102c2d546038002002c00480150006003c1dd83c507aa14dc29a801704f208ec2fb8145086a09c42ce83cf07ba10f41df859704e609f4134842b05a2052c13681a505320a741618157032e056c0c782a7030e05a40bf8177055d1806000800b0012005400780070026004424e853d0a7217dc0a2843707be0f6c21d85d70962124c2d445ff8002002c00480150006003c003801300220f5424e853d0a7214dc29a85f70286051421b8405080e0f342ce83c907be0f6c21d85a90962175a2fec0010016002400a8003001e001c009800500220f5424e853d0a7214dc29a8017006600f411d85f7028a10d424983e50bae122c247843b0b86167412e846f08f615e42cd85970b06118413385ce8bf700040058009002a003c00380130022127429e85390bee051421a8437079a0ffc1ee843d0b5a124c2eb45f98006003c00883c50bee051421b842d080a167a2fbc141027d) (ReplayFast.packedGroup 6 0x10d421b85ff04a2051c300826b029a1814224844b07ca129c227826d04e20a6c304849b093209f413985fb04de1674150809b02b6032c15380bf018a05a42dd82af0a7605dc0bf8187031e065c16181a505a206dc0e081cb03aa077c17a81ed05fe07d414481fd0616082c189831904320c9c14a83990bc20a3a2fdc0010016002400a8003001e001c0098011076e0f1c23f84810a8614f429c85370a6a09e4143828d052200fc11c822104360c6c106830d03fe07dc2fb8145086a10dc300826b079a0ffc1df826902960a6414e815702b60a9c0b482af02ee05fc0c3818f032e0b0c0d282d1036e07040e581d503be0bd40f682ff03ea0a240fe830b04160c6410c8321064e0a542fd839d01520a4c06584f1017a16b2304c0010016002400a8003001e001c00983b707760f1c23e847f090214f429c85370a6a09e4143828d052200fc11c822104360c6c106830d03fe1804135828b060a07b417a81df03aa072c0e081b7035e069c1628199032206240c081790c1209cc158816b0552057430583cd0bfa02a408080cb022a02d408486028c1700040058009002a000c007800700260edc1dc83d5093a14f429c85370a6a1804135826f0b3a0a8c084829d022a0a64080814b0bae10e413446098002002c0048015076e0ee429a82790c0209ac21f83d907ba09f4134826f05a2052c0d2829905860a740cb82a3031e05740c382a902fe05ac0bb81708c0b00040058009002a000c0078007002600441db83b9078e0f5423e847f0902150c29e85390a6e14d413c8287051a0a4401f82390442086c18d820d061a07fc2fb8145086a10dc300826b0c0a1824145830503da0bd40ef81d5039607040db81af034e0b140cc8191031206040bc85fd04de182c2418487087e0f6413e826902960a640a982a102b617e40b4816f02ea05f40c2818d032a0b040d182cf036a06fc0e481d303ba0bcc0f582fd06060a240fe830b04160c4c18c8219064e0a541cc828f098e16a405d80cf019603cc04d80e70b3a10b42db460b8002002c00480150006003c003801300220edc1dd83c5078e11fc240849d0a8614f429c85370a6a09e4143828d052200fc11c822104360c6c300826b04e6175c158843902d609a40a5829902a60a840ad85f902d20abc0bb82b702fe061c0c78197058606940d681b505ae06fc0e481d303ba0bcc0f582fd06060a240fe830b04160c4c18c821906420c9c14a8399073a0a3c14984c70c1610b4215827104da0aa414e815d0545182e0088017047617dc0a18145086a10dc2db810f0c160454204840701ee09d42cd834509c209fa2fcc003001e00441e28017047617dc0a28435086e17fc128814702c60a9c0ae8271054610b414e85b704da039c09580f30262033408b85f908ee164a2fec0010016002400a80070026127429e853907ba10f42eb46098002002c00480150006003c003801300220edc1dd83c5078e11fc24085430a7a14e429b853504f20a1c1468291007e08e42fb8145086a10dc300826b0962126c24c849304fa09cc30585b7085a10ac138826d0c120f341df85fd04d20a540a583270532086414e831902ae082c0ad830b054e07f40b481f5055e07b40bb82f502fe077c0c381d5031e072c0cb81c1058606dc16881a48c1300040058009002a000c007800500220edc1dc83d50a7214dc29a85ff048a1804135814d04de1674304812707ce04c408d85a68c17002400a8005002214e429a85f7028a10dc2ff82450c0202fc07380cb01e6027406785a907ce169a2fec0010016002400a8003001e00441db83c5078e14dc29a801704f20a1c11d85f7028a10d421b860104d60f3c1e983bf04e209a40a582990bf60bd40ef81d5039607040db82d1034a0b0c0cb818f030e05fc0bb82af02d20a9c0ad8157053a09b421585b70b2e043c08a80f68bf7002400a80070026004423f84810a7a14e41468291007e08e4110821b0636083418681ff03ee17dc0a28435086e07b417f81f5051207f41cc839d0616082c1898319051e0c8414984f109de17ec06880f301ce03c42dd853f0bdd1816000800b00120054001800f000e004c0028011076e0f1c1ea847d08fe120429e85390a6e14d4143828d052200fc11c822104360c6c106830d03fe17dc0a28435086e17fc122860104d602a408080cb022a02d405d80bf0212042c2db842d0b3a0f341ee8603036e07040e581d503be0bd40f68305051612c424985a907ce169a300c0010016002400a8003001e001c009801107720eec1e283c708fa11fc240849d0a7a14e429b853504f20a1c1468291007e08e4110821b0636083418681ff0bee051421a843707920f7c1e883c107b610ec1de827104de09cc13e82690296053c30386090516175c18280a903da032c17a80bf03be16dc0ea842b039609b40e0829b036e0a84168815b034a0a9c1618169032e0abc0c78177030e05fa304c0110bee051425884930c11181e00480150006003c003801300220f1c23f84810a8614f429c85370a6a09e4143828d052200fc11c822104360c6c106830d03fe07dc25d842f04da0a6c150815b054e05a4157817702fe061c0c781970586069416881b70382072c0ea81df05ea07b417f81f5051207f4185820b06260c64147821907320c9c14a460980120054001800f000e004c00883c708fe)) (q (ReplayFast.packedGroup 5 0x1c0098011078e11f423f84810a8614f429c8537050e0a34148803f0472088410d831b041a0c340ff8605097617ec14583050c0206d40df81c903a6077417981eb05fa0c0c14481fd0616082c1898319051e08641cc832705291806000800b00120054001800f00220edc1dc83bb0a6a09e4300826b0c0a10bc136860907a609bc0d681a50586065c0c7818702fe05dc2fb8273087e0f6413e8269059e052c0d1829905820a740ca82a3031a05740c2816302fa05a40ba816e8bef00040058009002a000c0078011076e0ee429a82790c0209ac0a68605085e09b414d860907a609bc150815b02c2059c15782ad02d205d40b1817d02ba0614151818d053a065414c82c10296068c13482cf087209f2304c003001e00441e28605085e09b42fd860904e117ee000800b00120054001800f000e004c00883b707720eec1e283c70a6e14d413c82870c0209ac302842f04da17ec17a81df03aa072c0e081b70936126413e827305a217dc0d2826f05860f4c1df819704e209a40c7814b030e0a640bf829d02ee055c157815b02d20a9a2fdc009002a001c009847f0902150c29e8539051a0a4401f823903da17ec0fa829503fa0c9c18582190632082a2fbc0010016002400a8003001e001c009800500220edc1e283c708fe12042a1853d0a7214dc29a801704f20a1c1468291007e08ec11c85f7028a17fc12881470c0209ac0a6860509760fcc217826d05360a84303815b04e20584216840502ce0ab40ba817d030a06340ca82c103460b3c0da81bf0392074c0ee82f303d607cc0fd830904120c5c10b860b052a15fc1938325009608641118061063208dc026820b06220c2c14781fd06ee0dd40fa82fd05120e3c2be837306e21512305c009002a000c0078007002600441e3847f090214f429c85370a6a09e4143828d052200fc11c82210c0a12ec21885fb05ea077c0ea81cb038206dc16b82d1034a0b0c0cb818f030e05fc15a8275068a09fc24a860b0bfa0c2c0fe81f505fa0a241cc839d051e0a4c1888321063117f60048015000e004c00884810a7a0a4401f82390442086c18d86050976082c1898319051e0c841cf82928c17001c0098005002211f400b823b0bee051421a860507ea12ac27884e109d2166c2ec80e101e6035a2fdc009002a001c009801108fe120429e8539051a0a4401f82390442086c18d820d061a07fc0fb8605097607b417f81f5051207f41cc830b06260a3a302c0010016002400a8003001e001c009800500220edc1dc83bb078a0f1c1ea847f0902150c29e85390a6e14d413c8287051a0a4401f82390442086c18d820d061a07fc0fb85f7028a) (ReplayFast.packedGroup 0 0x2400a8003001e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_13 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_13).2 = 0x18000000100002002000000000200000240000080000000050400800181010260 := by rfl
theorem last_13 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x18000000100002002000000000200000240000080000000050400800181010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_13 ok_13
set_option maxRecDepth 65536 in
private def pr_14 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x485330029)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_14 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_14).2 = 0x8000000000000000000000000000000080000000000000000000000000000000 := by rfl
theorem last_14 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000000000000000000000000080000000000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_14 ok_14
set_option maxRecDepth 65536 in
private def pr_15 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x230491)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_15 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_15).2 = 0x2000000000000000000000000000000020000000000000000 := by rfl
theorem last_15 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_15 ok_15
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
private theorem unit_pin {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have b64 : plus l z d 64 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 64 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j10.mpr trivial)
  have b128 : plus l z d 128 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 128 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b23 : plus l z d 23 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j12.mpr trivial)
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ (∃ i,(z i).2.val=32 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  have b16 : plus l z d 16 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 16 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b8 : plus l z d 8 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 7 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
  by_cases h_96 : (∃ i,(z i).2.val=31 ∧ (z i).1≠(z 0).1)
  ·
    have b96 : plus l z d 96 = true := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 96 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 31 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact eq.mpr (h_96)
    by_cases h_32 : (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1)
    ·
      have b32 : plus l z d 32 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 31 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_32)
      exact peel_all [65,193] _ (Reuse27.last_15 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b32,b96]) rfl
    ·
      have b32 : plus l z d 32 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 31 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_32) (eq.mp a))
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
          exact peel_all [127,255] _ (Reuse27.last_14 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b63,b127]) rfl
        ·
          have b63 : plus l z d 63 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 63 = true ↔ (∃ i,(z i).2.val=62 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 62 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_63) (eq.mp a))
          exact peel_all [5,6,9,16,24,31,32,47,58,64,66,103,126,129,153,193,205,224,255,256] _ (Reuse27.last_13 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b15,b16,b23,b29,b32,b33,b51,b63,b64,b76,b96,b102,b112,b127,b128]) rfl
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
          by_cases h_78 : (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1)
          ·
            have b78 : plus l z d 78 = true := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 13 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact eq.mpr (h_78)
            by_cases h_14 : (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1)
            ·
              have b14 : plus l z d 14 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 13 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_14)
              exact peel_all [29,31] _ (Reuse27.last_12 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b14,b15]) rfl
            ·
              have b14 : plus l z d 14 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 13 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_14) (eq.mp a))
              exact peel_all [5,6,9,16,24,28,31,32,47,58,64,66,103,127,129,153,157,193,205,224,254,256] _ (Reuse27.last_11 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b14,b15,b16,b23,b29,b32,b33,b51,b63,b64,b76,b78,b96,b102,b112,b127,b128]) rfl
          ·
            have b78 : plus l z d 78 = false := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 13 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact Bool.eq_false_iff.mpr (fun a => (h_78) (eq.mp a))
            by_cases h_14 : (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1)
            ·
              have b14 : plus l z d 14 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 13 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_14)
              exact peel_all [29,31] _ (Reuse27.last_10 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b14,b15]) rfl
            ·
              have b14 : plus l z d 14 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 13 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_14) (eq.mp a))
              exact peel_all [5,6,9,16,24,28,31,47,58,64,66,103,127,129,153,156,193,205,224,254,256] _ (Reuse27.last_9 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b14,b15,b23,b29,b32,b33,b51,b63,b64,b76,b78,b96,b102,b112,b127,b128]) rfl
        ·
          have b63 : plus l z d 63 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 63 = true ↔ (∃ i,(z i).2.val=62 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 62 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_63) (eq.mp a))
          exact peel_all [5,6,9,16,24,31,47,58,64,66,103,126,129,153,193,205,224,254,256] _ (Reuse27.last_8 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b15,b23,b29,b32,b33,b51,b63,b64,b76,b96,b102,b112,b127,b128]) rfl
  ·
    have b96 : plus l z d 96 = false := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 96 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 31 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact Bool.eq_false_iff.mpr (fun a => (h_96) (eq.mp a))
    by_cases h_32 : (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1)
    ·
      have b32 : plus l z d 32 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 31 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_32)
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
          exact peel_all [125,253] _ (Reuse27.last_7 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b62,b126]) rfl
        ·
          have b62 : plus l z d 62 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 62 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 61 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_62) (eq.mp a))
          exact peel_all [5,6,9,16,24,31,32,47,58,65,66,103,124,129,153,192,205,224,253,256] _ (Reuse27.last_6 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b15,b16,b23,b29,b32,b33,b51,b62,b64,b76,b96,b102,b112,b126,b128]) rfl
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
          exact peel_all [5,6,9,16,31,32,47,58,65,66,103,125,129,153,192,205,224,252,256] _ (Reuse27.last_5 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b15,b16,b23,b29,b32,b33,b51,b62,b64,b76,b96,b102,b112,b126,b128]) rfl
        ·
          have b62 : plus l z d 62 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 62 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 61 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_62) (eq.mp a))
          exact peel_all [5,6,9,16,24,31,32,47,58,65,66,103,124,129,153,192,205,224,252,256] _ (Reuse27.last_4 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b15,b16,b23,b29,b32,b33,b51,b62,b64,b76,b96,b102,b112,b126,b128]) rfl
    ·
      have b32 : plus l z d 32 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 31 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_32) (eq.mp a))
      by_cases h_78 : (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1)
      ·
        have b78 : plus l z d 78 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 13 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_78)
        by_cases h_14 : (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1)
        ·
          have b14 : plus l z d 14 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 13 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_14)
          exact peel_all [29,31] _ (Reuse27.last_3 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b14,b15]) rfl
        ·
          have b14 : plus l z d 14 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 13 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_14) (eq.mp a))
          exact peel_all [5,6,9,16,24,28,31,47,58,64,66,103,129,153,157,192,205,224,256] _ (Reuse27.last_2 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b14,b15,b23,b29,b32,b33,b51,b64,b76,b78,b96,b102,b112,b128]) rfl
      ·
        have b78 : plus l z d 78 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 13 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_78) (eq.mp a))
        by_cases h_14 : (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1)
        ·
          have b14 : plus l z d 14 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 13 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_14)
          exact peel_all [29,31] _ (Reuse27.last_1 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b14,b15]) rfl
        ·
          have b14 : plus l z d 14 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 13 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_14) (eq.mp a))
          exact peel_all [5,6,9,16,24,28,31,47,58,64,66,103,129,153,156,192,205,224,256] _ (Reuse27.last_0 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b14,b15,b23,b29,b32,b33,b51,b64,b76,b78,b96,b102,b112,b128]) rfl
