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
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 131403384971311)) (leaf 43756789853)) (.fork (.fork (leaf 5021876) (leaf 1252872095844639916863203786938)) (leaf 70926620696633))) (.fork (.fork (.fork (leaf 4424117) (leaf 140204578398331)) (leaf 463107498759)) (.fork (leaf 56302275) (leaf 103915996749877)))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 138001260109979)) (leaf 443375084243)) (.fork (leaf 54893079) (leaf 86322065793051))) (.fork (.fork (.fork (leaf 4473315) (leaf 1054795642494563965795006758954)) (leaf 11545476112387)) (.fork (leaf 57809787) (leaf 119311441666201))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bothC h 45 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 25 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 21 42 7 (by decide +kernel))⟩,⟨(monoC true 20 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 8 16 3 (by decide +kernel))⟩,⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 625) (leaf 133606435217507)) (leaf 51809779796)) (.fork (leaf 54122937) (leaf 70927023808577))) (.fork (.fork (.fork (leaf 4456847) (leaf 871577491081897872010833952800)) (leaf 470758843163)) (.fork (leaf 56908557) (leaf 109411541508227)))) (.fork (.fork (.fork (.fork (leaf 4325729) (leaf 139100905971885)) (leaf 454382281457)) (.fork (leaf 55646835) (leaf 99509627953203))) (.fork (.fork (.fork (leaf 4522397) (leaf 1138976170883411369896696709196)) (leaf 53332689936415)) (.fork (leaf 58384725) (leaf 124807926014083))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 41 (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,(incC true 15 31 8 (by decide +kernel))⟩,⟨(monoC true 16 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 132506789159081)) (leaf 48453926946)) (.fork (leaf 53385567) (leaf 70926889590881))) (.fork (.fork (.fork (leaf 4440517) (leaf 747768376060085868192602570766)) (leaf 466060649233)) (.fork (leaf 56531679) (leaf 106114751783085)))) (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 138004481728683)) (leaf 451160662759)) (.fork (leaf 55401045) (leaf 95118829920301))) (.fork (.fork (.fork (leaf 4489713) (leaf 1129066605497276867736515969096)) (leaf 35738221977645)) (.fork (leaf 58203051) (leaf 124801482793059))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨(monoC true 4 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩,(incC true 23 47 7 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,(incC true 13 26 6 (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 136904835899561)) (leaf 54225993848)) (.fork (leaf 54532587) (leaf 76425118900227))) (.fork (.fork (.fork (leaf 4456945) (leaf 1010214688548219814063071363096)) (leaf 475322802985)) (.fork (leaf 57269049) (leaf 114912724033613)))) (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 139105067163771)) (leaf 457335431929)) (.fork (leaf 55974555) (leaf 101716972740661))) (.fork (.fork (.fork (leaf 4555177) (leaf 1223161534459014884902752075886)) (leaf 66528305913909)) (.fork (leaf 41877512257) (leaf 128108474212521))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 59 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩,⟨(monoC true 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 17 35 8 (by decide +kernel))⟩,⟨(monoC true 18 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 31 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 132503030849709)) (leaf 46574649350)) (.fork (leaf 53002939) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 4432411) (leaf 140204713140347)) (leaf 464584073995)) (.fork (leaf 56367819) (leaf 105015105871919)))) (.fork (.fork (.fork (.fork (leaf 4227457) (leaf 138003542139035)) (leaf 445120127705)) (.fork (leaf 55073325) (leaf 89619526868995))) (.fork (.fork (.fork (leaf 4489633) (leaf 1084509830362490931464203714614)) (leaf 29140078338053)) (.fork (leaf 58006419) (leaf 120407060602907))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,(incC true 22 44 7 (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 9 19 5 (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 136901614280857)) (leaf 52883652708)) (.fork (leaf 54335955) (leaf 70927023825015))) (.fork (.fork (.fork (leaf 4456897) (leaf 950815326183454880137596371008)) (leaf 472369652513)) (.fork (leaf 57088803) (leaf 112711552868493)))) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 139104933028021)) (leaf 455858856691)) (.fork (leaf 55810695) (leaf 99517413531813))) (.fork (.fork (.fork (leaf 4530727) (leaf 1178595087991454503742496538716)) (leaf 61029808201775)) (.fork (leaf 39058595863) (leaf 125908377247941))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 48, 32, 128] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(incC true 16 32 8 (by decide +kernel))⟩,⟨(monoC true 17 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 577) (leaf 132507191861423)) (leaf 50467438656)) (.fork (leaf 53762445) (leaf 70926889607285))) (.fork (.fork (.fork (leaf 4440547) (leaf 817101480593356629586108497930)) (leaf 467671458581)) (.fork (leaf 56711925) (leaf 107211712913411)))) (.fork (.fork (.fork (.fork (leaf 4276535) (leaf 138005018534011)) (leaf 452771472107)) (.fork (leaf 55581291) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 4506057) (leaf 1134023806189564056888371396682)) (leaf 44535523155985)) (.fork (leaf 58384671) (leaf 124805778268291))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(incC true 24 49 8 (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩,⟨(monoC true 16 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel))⟩,⟨(endC h 14 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 136905372803301)) (leaf 437334549187)) (.fork (leaf 54712833) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 4473241) (leaf 1020129090227928585098253926428)) (leaf 476933612333)) (.fork (leaf 57465681) (leaf 118207768879239)))) (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 140203907735727)) (leaf 461496689413)) (.fork (leaf 56138415) (leaf 102814740275227))) (.fork (.fork (.fork (leaf 4972718) (leaf 1242968575382764907675556429942)) (leaf 70925010313297)) (.fork (leaf 42817151055) (leaf 130303738617901))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,(incC true 4 8 2 (by decide +kernel))⟩,⟨(monoC true 11 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel))⟩,(incC true 30 61 11 (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩,(incC true 20 41 6 (by decide +kernel))⟩,⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 131405532717255)) (leaf 45099130993)) (.fork (leaf 5218911) (leaf 70926621089857))) (.fork (.fork (.fork (leaf 4424177) (leaf 140204578791547)) (leaf 464315605771)) (.fork (leaf 56335047) (leaf 103915996995637)))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 138001528610971)) (leaf 443643552467)) (.fork (leaf 55040553) (leaf 87421576536091))) (.fork (.fork (.fork (leaf 4473337) (leaf 1064700371882249584611865968782)) (leaf 25840603766799)) (.fork (leaf 57842559) (leaf 120406926254107))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide)) (by decide +kernel))⟩,(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 8 16 5 (by decide +kernel))⟩,⟨(monoC true 13 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 134702591025205)) (leaf 52212482138)) (.fork (leaf 54303183) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 4456865) (leaf 935920755438411884356153589818)) (leaf 472101184289)) (.fork (leaf 57056031) (leaf 111610833232003)))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 139104127393965)) (leaf 455590388467)) (.fork (leaf 55777923) (leaf 99516339658901))) (.fork (.fork (.fork (leaf 4522433) (leaf 1138976170883411369896697168012)) (leaf 56628540203047)) (.fork (leaf 38118957065) (leaf 125906229502117))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 44 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,(incC true 27 55 8 (by decide +kernel))⟩,⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 132506789388489)) (leaf 49796268086)) (.fork (leaf 53582199) (leaf 70926889607261))) (.fork (.fork (.fork (leaf 4440525) (leaf 767577834835439091427274178582)) (leaf 466329117457)) (.fork (leaf 56679153) (leaf 106115557138605)))) (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 138004750229731)) (leaf 452503003883)) (.fork (leaf 55433817) (leaf 96211495673899))) (.fork (.fork (.fork (leaf 4497955) (leaf 1129071441495703231432567619656)) (leaf 37933755179011)) (.fork (leaf 58383297) (leaf 124802288115811))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 23 47 9 (by decide +kernel))⟩,⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 14 28 5 (by decide +kernel))⟩,⟨(monoC true 15 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 136905372803241)) (leaf 54628696190)) (.fork (leaf 54680061) (leaf 80823433846787))) (.fork (.fork (.fork (leaf 4465183) (leaf 1010224360840251973481186525208)) (leaf 476665144109)) (.fork (leaf 57432909) (leaf 117110136316053)))) (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 140200686117039)) (leaf 460154348287)) (.fork (leaf 56007327) (leaf 101717107974297))) (.fork (.fork (.fork (leaf 4555261) (leaf 1228113899115955198962762645616)) (leaf 69823216607263)) (.fork (leaf 42682916941) (leaf 129207851573347))))) :=
  ⟨⟨⟨⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(incC true 30 61 9 (by decide +kernel))⟩,⟨(monoC true 26 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,(incC true 19 38 7 (by decide +kernel))⟩,⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 132505178579145)) (leaf 47380054034)) (.fork (leaf 53188935) (leaf 70926889525345))) (.fork (.fork (.fork (leaf 4440493) (leaf 708149458509379421723259224078)) (leaf 464852542219)) (.fork (leaf 56498907) (leaf 106113677893785)))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 138004481400955)) (leaf 450892194535)) (.fork (leaf 55237185) (leaf 91818818592899))) (.fork (.fork (.fork (leaf 4489645) (leaf 1109271653573455062324326301760)) (leaf 34638307647519)) (.fork (leaf 58039191) (leaf 121506840682651))))) :=
  ⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(incC true 22 44 9 (by decide +kernel))⟩,⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 13 26 4 (by decide +kernel))⟩,⟨(monoC true 14 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 136903762026649)) (leaf 53689057392)) (.fork (leaf 54499815) (leaf 72019286728707))) (.fork (.fork (.fork (leaf 4456911) (leaf 985452865374135659451705769998)) (leaf 473846227747)) (.fork (leaf 57236277) (leaf 113812943986823)))) (.fork (.fork (.fork (.fork (leaf 4407727) (leaf 139105066770555)) (leaf 457066963705)) (.fork (leaf 55941783) (leaf 100616656707719))) (.fork (.fork (.fork (leaf 4538781) (leaf 1198399711211152762293703704676)) (leaf 62128917192721)) (.fork (leaf 40669405231) (leaf 125909316690019))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(monoC true 18 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 133605898084451)) (leaf 51004375112)) (.fork (leaf 53942691) (leaf 70927023743041))) (.fork (.fork (.fork (leaf 4440571) (leaf 827006209981051255601953849358)) (leaf 470490374939)) (.fork (leaf 56875785) (leaf 107213323526147)))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 138005152948451)) (leaf 454113813233)) (.fork (leaf 55614063) (leaf 97318524526761))) (.fork (.fork (.fork (leaf 4506097) (leaf 1138976170440675999679115264076)) (leaf 53331750395921)) (.fork (leaf 58384695) (leaf 124806583574659))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 35 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(incC true 26 52 7 (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 15 31 6 (by decide +kernel))⟩,⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,⟨(endC h 26 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 137997233135739)) (leaf 440421933773)) (.fork (leaf 54860307) (leaf 85222151577731))) (.fork (.fork (.fork (leaf 4473269) (leaf 1049828770395719859609753681960)) (leaf 478410187567)) (.fork (leaf 57645927) (leaf 119311307448473)))) (.fork (.fork (.fork (.fork (leaf 4424105) (leaf 140204444672183)) (leaf 461765157637)) (.fork (leaf 56171187) (leaf 103915459813421))) (.fork (.fork (.fork (leaf 5014111) (leaf 1247920940039705215139034103928)) (leaf 70926084087873)) (.fork (leaf 43219853397) (leaf 130307497500845))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(incC true 6 13 3 (by decide +kernel))⟩,⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(incC true 31 62 11 (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 131404458745903)) (leaf 44964896879)) (.fork (.fork (leaf 5218380) (leaf 1257824460501553204927940493436)) (leaf 70926620958809))) (.fork (.fork (.fork (leaf 4424129) (leaf 140204578660475)) (leaf 463241732871)) (.fork (leaf 56318661) (leaf 103915996946589)))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 138001394393243)) (leaf 443509318355)) (.fork (leaf 55024167) (leaf 86322065858587))) (.fork (.fork (.fork (leaf 4473317) (leaf 1059748007188411278803332268172)) (leaf 22541129293829)) (.fork (leaf 57826173) (leaf 119311441666247))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bothC h 54 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(monoC true 13 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 134702322065461)) (leaf 51944013910)) (.fork (leaf 54139323) (leaf 70927023808609))) (.fork (.fork (.fork (leaf 4456857) (leaf 901291679798411096616602468428)) (leaf 470893077275)) (.fork (leaf 56924943) (leaf 109412615250051)))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 139103053652125)) (leaf 455456154355)) (.fork (leaf 55761537) (leaf 99513654517813))) (.fork (.fork (.fork (leaf 4522401) (leaf 1138976170883411369896697167948)) (leaf 53332690001951)) (.fork (leaf 58399683) (leaf 124808194449539))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,(incC true 26 52 10 (by decide +kernel))⟩,⟨(monoC true 23 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨(monoC true 17 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 132506789388457)) (leaf 48856629288)) (.fork (leaf 53565813) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 4440523) (leaf 767577834835439090877182820374)) (leaf 466194883345)) (.fork (leaf 56548065) (leaf 106115288703129)))) (.fork (.fork (.fork (.fork (leaf 4260127) (leaf 138004616012003)) (leaf 452368769771)) (.fork (leaf 55417431) (leaf 95119231787051))) (.fork (.fork (.fork (leaf 4489725) (leaf 1129071441200555326253214793800)) (leaf 35738356146207)) (.fork (leaf 58219437) (leaf 124801751244899))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 19 (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 23 47 8 (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(monoC true 15 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 136904835899593)) (leaf 54494462076)) (.fork (leaf 54663675) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4456953) (leaf 1010224360840220446634527490072)) (leaf 475457037097)) (.fork (leaf 57285435) (leaf 114912858317001)))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 139105067229307)) (leaf 460020114175)) (.fork (leaf 55990941) (leaf 101716973658265))) (.fork (.fork (.fork (leaf 4555257) (leaf 1228113899115946189564484649072)) (leaf 68723570810925)) (.fork (leaf 42548682827) (leaf 129207851311203))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(incC true 29 59 11 (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 19 38 6 (by decide +kernel))⟩,⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 132504104607917)) (leaf 46843117578)) (.fork (leaf 53008689) (leaf 70926889525313))) (.fork (.fork (.fork (leaf 4440475) (leaf 673482905652448238364382052364)) (leaf 464718308107)) (.fork (leaf 56482521) (leaf 105015105904687)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 138003676356763)) (leaf 445254361817)) (.fork (leaf 55220799) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 4489643) (leaf 1109271653573446052925511303232)) (leaf 34636696870935)) (.fork (leaf 58022805) (leaf 120409073868827))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 136903761928345)) (leaf 53286355050)) (.fork (leaf 54483429) (leaf 72018749857795))) (.fork (.fork (.fork (leaf 4456905) (leaf 955748349207967563039883952259)) (leaf 473711993635)) (.fork (leaf 57105189) (leaf 112711552966797)))) (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 139105066262651)) (leaf 456932729593)) (.fork (leaf 55827081) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 4538777) (leaf 1193447346517305449837751713954)) (leaf 62127843418129)) (.fork (leaf 40132468775) (leaf 125909316427875))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,(incC true 28 56 9 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(incC true 17 35 5 (by decide +kernel))⟩,⟨(monoC true 17 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 133605897822307)) (leaf 50601672770)) (.fork (leaf 53926305) (leaf 70927023611969))) (.fork (.fork (.fork (leaf 4440549) (leaf 827006209981051255601953816590)) (leaf 467805692693)) (.fork (leaf 56728311) (leaf 107212249784323)))) (.fork (.fork (.fork (.fork (leaf 4292895) (leaf 138005018599603)) (leaf 453979579121)) (.fork (leaf 55597677) (leaf 97318390046765))) (.fork (.fork (.fork (leaf 4506061) (leaf 1138971334737397541162416439372)) (leaf 52232641437727)) (.fork (leaf 58384685) (leaf 124806046703747))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,(incC true 15 31 5 (by decide +kernel))⟩,⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 136905641205941)) (leaf 437468783299)) (.fork (leaf 54843921) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 4473257) (leaf 1030033819615609698666218127392)) (leaf 478275953455)) (.fork (leaf 57629541) (leaf 119307817394327)))) (.fork (.fork (.fork (.fork (leaf 4424089) (leaf 140203907735759)) (leaf 461630923525)) (.fork (leaf 56154801) (leaf 102814874558491))) (.fork (.fork (.fork (leaf 5014110) (leaf 1247920940039696207939779362936)) (leaf 70925010329681)) (.fork (leaf 42951385169) (leaf 130303738880045))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 4 8 3 (by decide +kernel))⟩,⟨(monoC true 12 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(incC true 31 62 10 (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(incC true 20 41 7 (by decide +kernel))⟩,⟨(monoC true 19 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 40, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 132503030833321)) (leaf 45501833335)) (.fork (leaf 52822711) (leaf 70926621089889))) (.fork (.fork (.fork (leaf 4424185) (leaf 140204578857083)) (leaf 464449839883)) (.fork (leaf 56351433) (leaf 103916265447477)))) (.fork (.fork (.fork (.fork (leaf 4227437) (leaf 138003407790235)) (leaf 444985893593)) (.fork (leaf 55056939) (leaf 89619258433539))) (.fork (.fork (.fork (leaf 4489627) (leaf 1079557465668652625655670014100)) (leaf 26941189365777)) (.fork (leaf 57990033) (leaf 120406926319643))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 22 44 6 (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 9 19 4 (by decide +kernel))⟩,⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 134705007239381)) (leaf 52615184480)) (.fork (leaf 54319569) (leaf 70927023824991))) (.fork (.fork (.fork (leaf 4456873) (leaf 950815326183454880137059500096)) (leaf 472235418401)) (.fork (leaf 57072417) (leaf 112706183602251)))) (.fork (.fork (.fork (.fork (leaf 4407703) (leaf 139104664461493)) (leaf 455724622579)) (.fork (leaf 55794309) (leaf 99516876496949))) (.fork (.fork (.fork (leaf 4522489) (leaf 1143923699357457876775989264462)) (leaf 56630687948871)) (.fork (leaf 38655893521) (leaf 125907840344261))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel))⟩,(carry (missingC h 47 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩,(incC true 27 55 9 (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 16 32 7 (by decide +kernel))⟩,⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 132507057627309)) (leaf 50064736314)) (.fork (leaf 53746059) (leaf 70926889607277))) (.fork (.fork (.fork (leaf 4440541) (leaf 792339655980340863884071403552)) (leaf 467537224469)) (.fork (leaf 56695539) (leaf 107211444477955)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 138005018271867)) (leaf 452637237995)) (.fork (leaf 55450203) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 4506025) (leaf 1129071441495734758279226654792)) (leaf 40133315338245)) (.fork (leaf 58384657) (leaf 124805644050563))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,(incC true 24 49 7 (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 14 28 6 (by decide +kernel))⟩,⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(endC h 7 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 136905372803273)) (leaf 434381398715)) (.fork (leaf 54696447) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 4473219) (leaf 1015176725534081272640691126410)) (leaf 476799378221)) (.fork (leaf 57449295) (leaf 117111747322053)))) (.fork (.fork (.fork (.fork (leaf 4407799) (leaf 140200686117047)) (leaf 460288582399)) (.fork (leaf 56122029) (leaf 102814740209691))) (.fork (.fork (.fork (leaf 4563499) (leaf 1228113899115955198964373520496)) (leaf 70925010280529)) (.fork (leaf 42686259806) (leaf 129207986053219))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,(incC true 2 4 2 (by decide +kernel))⟩,⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩,⟨(monoC true 19 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 132505178595533)) (leaf 48051224604)) (.fork (leaf 53205321) (leaf 70926889590849))) (.fork (.fork (.fork (leaf 4440501) (leaf 742796666782183246296282071052)) (leaf 465926415121)) (.fork (leaf 56515293) (leaf 106114751766697)))) (.fork (.fork (.fork (.fork (leaf 4243821) (leaf 138004481663099)) (leaf 451026428647)) (.fork (leaf 55253571) (leaf 94018647187587))) (.fork (.fork (.fork (leaf 4489665) (leaf 1119166712108022117865006071876)) (leaf 35737953558581)) (.fork (leaf 58186665) (leaf 121510330736797))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 13 (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,(incC true 23 47 6 (by decide +kernel))⟩,⟨(monoC true 21 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 13 26 5 (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 136904835670185)) (leaf 53823291506)) (.fork (leaf 54516201) (leaf 72020360470531))) (.fork (.fork (.fork (leaf 4456943) (leaf 1005271996146404660473263865878)) (leaf 473980461859)) (.fork (leaf 57252663) (leaf 114912723574861)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 139105067032699)) (leaf 457201197817)) (.fork (leaf 55958169) (leaf 100617059377319))) (.fork (.fork (.fork (leaf 4538825) (leaf 1223161534422098876556561989742)) (leaf 65427854778423)) (.fork (leaf 41206341687) (leaf 127008827564131))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 17 35 7 (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 133606032564323)) (leaf 51407077454)) (.fork (leaf 53959077) (leaf 70927023743073))) (.fork (.fork (.fork (leaf 4440573) (leaf 841863304062557166928214392852)) (leaf 470624609051)) (.fork (leaf 56892171) (leaf 109411004637315)))) (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 138005287166179)) (leaf 454248047345)) (.fork (leaf 55630449) (leaf 98416693764227))) (.fork (.fork (.fork (leaf 4522393) (leaf 1138976170883411369896294056012)) (leaf 53331750412305)) (.fork (leaf 58384705) (leaf 124807791796355))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 38 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 26 52 8 (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(monoC true 16 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,⟨(endC h 31 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 138001260044443)) (leaf 440556167885)) (.fork (leaf 54876693) (leaf 85222285795459))) (.fork (.fork (.fork (leaf 4473289) (leaf 1049843277800734667185862017064)) (leaf 7147429601283)) (.fork (leaf 57662313) (leaf 119311441272983)))) (.fork (.fork (.fork (.fork (leaf 4424109) (leaf 140204577906811)) (leaf 462973264647)) (.fork (leaf 56187573) (leaf 103915728511021))) (.fork (.fork (.fork (leaf 5021748) (leaf 1247920940039705221736103870584)) (leaf 70926084087889)) (.fork (leaf 43488321625) (leaf 131403384938543))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 6 13 4 (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 21 42 6 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (dblC h 25 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 131403384971311)) (leaf 43756789853)) (.fork (.fork (leaf 5021876) (leaf 1252872095844639916863203786938)) (leaf 70926620696633))) (.fork (.fork (.fork (leaf 4424117) (leaf 140204578398331)) (leaf 463107498759)) (.fork (leaf 56302275) (leaf 103915996749877)))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 138001260109979)) (leaf 443375084243)) (.fork (leaf 54893079) (leaf 86322065793051))) (.fork (.fork (.fork (leaf 4473315) (leaf 1054795642494563965795006758954)) (leaf 11545476112387)) (.fork (leaf 57809787) (leaf 119311441666201))))) (.fork (.fork (.fork (.fork (.fork (leaf 625) (leaf 133606435217507)) (leaf 51809779796)) (.fork (leaf 54122937) (leaf 70927023808577))) (.fork (.fork (.fork (leaf 4456847) (leaf 871577491081897872010833952800)) (leaf 470758843163)) (.fork (leaf 56908557) (leaf 109411541508227)))) (.fork (.fork (.fork (.fork (leaf 4325729) (leaf 139100905971885)) (leaf 454382281457)) (.fork (leaf 55646835) (leaf 99509627953203))) (.fork (.fork (.fork (leaf 4522397) (leaf 1138976170883411369896696709196)) (leaf 53332689936415)) (.fork (leaf 58384725) (leaf 124807926014083)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 132506789159081)) (leaf 48453926946)) (.fork (leaf 53385567) (leaf 70926889590881))) (.fork (.fork (.fork (leaf 4440517) (leaf 747768376060085868192602570766)) (leaf 466060649233)) (.fork (leaf 56531679) (leaf 106114751783085)))) (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 138004481728683)) (leaf 451160662759)) (.fork (leaf 55401045) (leaf 95118829920301))) (.fork (.fork (.fork (leaf 4489713) (leaf 1129066605497276867736515969096)) (leaf 35738221977645)) (.fork (leaf 58203051) (leaf 124801482793059))))) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 136904835899561)) (leaf 54225993848)) (.fork (leaf 54532587) (leaf 76425118900227))) (.fork (.fork (.fork (leaf 4456945) (leaf 1010214688548219814063071363096)) (leaf 475322802985)) (.fork (leaf 57269049) (leaf 114912724033613)))) (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 139105067163771)) (leaf 457335431929)) (.fork (leaf 55974555) (leaf 101716972740661))) (.fork (.fork (.fork (leaf 4555177) (leaf 1223161534459014884902752075886)) (leaf 66528305913909)) (.fork (leaf 41877512257) (leaf 128108474212521))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 132503030849709)) (leaf 46574649350)) (.fork (leaf 53002939) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 4432411) (leaf 140204713140347)) (leaf 464584073995)) (.fork (leaf 56367819) (leaf 105015105871919)))) (.fork (.fork (.fork (.fork (leaf 4227457) (leaf 138003542139035)) (leaf 445120127705)) (.fork (leaf 55073325) (leaf 89619526868995))) (.fork (.fork (.fork (leaf 4489633) (leaf 1084509830362490931464203714614)) (leaf 29140078338053)) (.fork (leaf 58006419) (leaf 120407060602907))))) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 136901614280857)) (leaf 52883652708)) (.fork (leaf 54335955) (leaf 70927023825015))) (.fork (.fork (.fork (leaf 4456897) (leaf 950815326183454880137596371008)) (leaf 472369652513)) (.fork (leaf 57088803) (leaf 112711552868493)))) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 139104933028021)) (leaf 455858856691)) (.fork (leaf 55810695) (leaf 99517413531813))) (.fork (.fork (.fork (leaf 4530727) (leaf 1178595087991454503742496538716)) (leaf 61029808201775)) (.fork (leaf 39058595863) (leaf 125908377247941)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 577) (leaf 132507191861423)) (leaf 50467438656)) (.fork (leaf 53762445) (leaf 70926889607285))) (.fork (.fork (.fork (leaf 4440547) (leaf 817101480593356629586108497930)) (leaf 467671458581)) (.fork (leaf 56711925) (leaf 107211712913411)))) (.fork (.fork (.fork (.fork (leaf 4276535) (leaf 138005018534011)) (leaf 452771472107)) (.fork (leaf 55581291) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 4506057) (leaf 1134023806189564056888371396682)) (leaf 44535523155985)) (.fork (leaf 58384671) (leaf 124805778268291))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 136905372803301)) (leaf 437334549187)) (.fork (leaf 54712833) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 4473241) (leaf 1020129090227928585098253926428)) (leaf 476933612333)) (.fork (leaf 57465681) (leaf 118207768879239)))) (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 140203907735727)) (leaf 461496689413)) (.fork (leaf 56138415) (leaf 102814740275227))) (.fork (.fork (.fork (leaf 4972718) (leaf 1242968575382764907675556429942)) (leaf 70925010313297)) (.fork (leaf 42817151055) (leaf 130303738617901)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 131405532717255)) (leaf 45099130993)) (.fork (leaf 5218911) (leaf 70926621089857))) (.fork (.fork (.fork (leaf 4424177) (leaf 140204578791547)) (leaf 464315605771)) (.fork (leaf 56335047) (leaf 103915996995637)))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 138001528610971)) (leaf 443643552467)) (.fork (leaf 55040553) (leaf 87421576536091))) (.fork (.fork (.fork (leaf 4473337) (leaf 1064700371882249584611865968782)) (leaf 25840603766799)) (.fork (leaf 57842559) (leaf 120406926254107))))) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 134702591025205)) (leaf 52212482138)) (.fork (leaf 54303183) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 4456865) (leaf 935920755438411884356153589818)) (leaf 472101184289)) (.fork (leaf 57056031) (leaf 111610833232003)))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 139104127393965)) (leaf 455590388467)) (.fork (leaf 55777923) (leaf 99516339658901))) (.fork (.fork (.fork (leaf 4522433) (leaf 1138976170883411369896697168012)) (leaf 56628540203047)) (.fork (leaf 38118957065) (leaf 125906229502117)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 132506789388489)) (leaf 49796268086)) (.fork (leaf 53582199) (leaf 70926889607261))) (.fork (.fork (.fork (leaf 4440525) (leaf 767577834835439091427274178582)) (leaf 466329117457)) (.fork (leaf 56679153) (leaf 106115557138605)))) (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 138004750229731)) (leaf 452503003883)) (.fork (leaf 55433817) (leaf 96211495673899))) (.fork (.fork (.fork (leaf 4497955) (leaf 1129071441495703231432567619656)) (leaf 37933755179011)) (.fork (leaf 58383297) (leaf 124802288115811))))) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 136905372803241)) (leaf 54628696190)) (.fork (leaf 54680061) (leaf 80823433846787))) (.fork (.fork (.fork (leaf 4465183) (leaf 1010224360840251973481186525208)) (leaf 476665144109)) (.fork (leaf 57432909) (leaf 117110136316053)))) (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 140200686117039)) (leaf 460154348287)) (.fork (leaf 56007327) (leaf 101717107974297))) (.fork (.fork (.fork (leaf 4555261) (leaf 1228113899115955198962762645616)) (leaf 69823216607263)) (.fork (leaf 42682916941) (leaf 129207851573347))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 132505178579145)) (leaf 47380054034)) (.fork (leaf 53188935) (leaf 70926889525345))) (.fork (.fork (.fork (leaf 4440493) (leaf 708149458509379421723259224078)) (leaf 464852542219)) (.fork (leaf 56498907) (leaf 106113677893785)))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 138004481400955)) (leaf 450892194535)) (.fork (leaf 55237185) (leaf 91818818592899))) (.fork (.fork (.fork (leaf 4489645) (leaf 1109271653573455062324326301760)) (leaf 34638307647519)) (.fork (leaf 58039191) (leaf 121506840682651))))) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 136903762026649)) (leaf 53689057392)) (.fork (leaf 54499815) (leaf 72019286728707))) (.fork (.fork (.fork (leaf 4456911) (leaf 985452865374135659451705769998)) (leaf 473846227747)) (.fork (leaf 57236277) (leaf 113812943986823)))) (.fork (.fork (.fork (.fork (leaf 4407727) (leaf 139105066770555)) (leaf 457066963705)) (.fork (leaf 55941783) (leaf 100616656707719))) (.fork (.fork (.fork (leaf 4538781) (leaf 1198399711211152762293703704676)) (leaf 62128917192721)) (.fork (leaf 40669405231) (leaf 125909316690019)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 133605898084451)) (leaf 51004375112)) (.fork (leaf 53942691) (leaf 70927023743041))) (.fork (.fork (.fork (leaf 4440571) (leaf 827006209981051255601953849358)) (leaf 470490374939)) (.fork (leaf 56875785) (leaf 107213323526147)))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 138005152948451)) (leaf 454113813233)) (.fork (leaf 55614063) (leaf 97318524526761))) (.fork (.fork (.fork (leaf 4506097) (leaf 1138976170440675999679115264076)) (leaf 53331750395921)) (.fork (leaf 58384695) (leaf 124806583574659))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 137997233135739)) (leaf 440421933773)) (.fork (leaf 54860307) (leaf 85222151577731))) (.fork (.fork (.fork (leaf 4473269) (leaf 1049828770395719859609753681960)) (leaf 478410187567)) (.fork (leaf 57645927) (leaf 119311307448473)))) (.fork (.fork (.fork (.fork (leaf 4424105) (leaf 140204444672183)) (leaf 461765157637)) (.fork (leaf 56171187) (leaf 103915459813421))) (.fork (.fork (.fork (leaf 5014111) (leaf 1247920940039705215139034103928)) (leaf 70926084087873)) (.fork (leaf 43219853397) (leaf 130307497500845))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 131404458745903)) (leaf 44964896879)) (.fork (.fork (leaf 5218380) (leaf 1257824460501553204927940493436)) (leaf 70926620958809))) (.fork (.fork (.fork (leaf 4424129) (leaf 140204578660475)) (leaf 463241732871)) (.fork (leaf 56318661) (leaf 103915996946589)))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 138001394393243)) (leaf 443509318355)) (.fork (leaf 55024167) (leaf 86322065858587))) (.fork (.fork (.fork (leaf 4473317) (leaf 1059748007188411278803332268172)) (leaf 22541129293829)) (.fork (leaf 57826173) (leaf 119311441666247))))) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 134702322065461)) (leaf 51944013910)) (.fork (leaf 54139323) (leaf 70927023808609))) (.fork (.fork (.fork (leaf 4456857) (leaf 901291679798411096616602468428)) (leaf 470893077275)) (.fork (leaf 56924943) (leaf 109412615250051)))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 139103053652125)) (leaf 455456154355)) (.fork (leaf 55761537) (leaf 99513654517813))) (.fork (.fork (.fork (leaf 4522401) (leaf 1138976170883411369896697167948)) (leaf 53332690001951)) (.fork (leaf 58399683) (leaf 124808194449539)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 132506789388457)) (leaf 48856629288)) (.fork (leaf 53565813) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 4440523) (leaf 767577834835439090877182820374)) (leaf 466194883345)) (.fork (leaf 56548065) (leaf 106115288703129)))) (.fork (.fork (.fork (.fork (leaf 4260127) (leaf 138004616012003)) (leaf 452368769771)) (.fork (leaf 55417431) (leaf 95119231787051))) (.fork (.fork (.fork (leaf 4489725) (leaf 1129071441200555326253214793800)) (leaf 35738356146207)) (.fork (leaf 58219437) (leaf 124801751244899))))) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 136904835899593)) (leaf 54494462076)) (.fork (leaf 54663675) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4456953) (leaf 1010224360840220446634527490072)) (leaf 475457037097)) (.fork (leaf 57285435) (leaf 114912858317001)))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 139105067229307)) (leaf 460020114175)) (.fork (leaf 55990941) (leaf 101716973658265))) (.fork (.fork (.fork (leaf 4555257) (leaf 1228113899115946189564484649072)) (leaf 68723570810925)) (.fork (leaf 42548682827) (leaf 129207851311203))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 132504104607917)) (leaf 46843117578)) (.fork (leaf 53008689) (leaf 70926889525313))) (.fork (.fork (.fork (leaf 4440475) (leaf 673482905652448238364382052364)) (leaf 464718308107)) (.fork (leaf 56482521) (leaf 105015105904687)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 138003676356763)) (leaf 445254361817)) (.fork (leaf 55220799) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 4489643) (leaf 1109271653573446052925511303232)) (leaf 34636696870935)) (.fork (leaf 58022805) (leaf 120409073868827))))) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 136903761928345)) (leaf 53286355050)) (.fork (leaf 54483429) (leaf 72018749857795))) (.fork (.fork (.fork (leaf 4456905) (leaf 955748349207967563039883952259)) (leaf 473711993635)) (.fork (leaf 57105189) (leaf 112711552966797)))) (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 139105066262651)) (leaf 456932729593)) (.fork (leaf 55827081) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 4538777) (leaf 1193447346517305449837751713954)) (leaf 62127843418129)) (.fork (leaf 40132468775) (leaf 125909316427875)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 133605897822307)) (leaf 50601672770)) (.fork (leaf 53926305) (leaf 70927023611969))) (.fork (.fork (.fork (leaf 4440549) (leaf 827006209981051255601953816590)) (leaf 467805692693)) (.fork (leaf 56728311) (leaf 107212249784323)))) (.fork (.fork (.fork (.fork (leaf 4292895) (leaf 138005018599603)) (leaf 453979579121)) (.fork (leaf 55597677) (leaf 97318390046765))) (.fork (.fork (.fork (leaf 4506061) (leaf 1138971334737397541162416439372)) (leaf 52232641437727)) (.fork (leaf 58384685) (leaf 124806046703747))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 136905641205941)) (leaf 437468783299)) (.fork (leaf 54843921) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 4473257) (leaf 1030033819615609698666218127392)) (leaf 478275953455)) (.fork (leaf 57629541) (leaf 119307817394327)))) (.fork (.fork (.fork (.fork (leaf 4424089) (leaf 140203907735759)) (leaf 461630923525)) (.fork (leaf 56154801) (leaf 102814874558491))) (.fork (.fork (.fork (leaf 5014110) (leaf 1247920940039696207939779362936)) (leaf 70925010329681)) (.fork (leaf 42951385169) (leaf 130303738880045)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 132503030833321)) (leaf 45501833335)) (.fork (leaf 52822711) (leaf 70926621089889))) (.fork (.fork (.fork (leaf 4424185) (leaf 140204578857083)) (leaf 464449839883)) (.fork (leaf 56351433) (leaf 103916265447477)))) (.fork (.fork (.fork (.fork (leaf 4227437) (leaf 138003407790235)) (leaf 444985893593)) (.fork (leaf 55056939) (leaf 89619258433539))) (.fork (.fork (.fork (leaf 4489627) (leaf 1079557465668652625655670014100)) (leaf 26941189365777)) (.fork (leaf 57990033) (leaf 120406926319643))))) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 134705007239381)) (leaf 52615184480)) (.fork (leaf 54319569) (leaf 70927023824991))) (.fork (.fork (.fork (leaf 4456873) (leaf 950815326183454880137059500096)) (leaf 472235418401)) (.fork (leaf 57072417) (leaf 112706183602251)))) (.fork (.fork (.fork (.fork (leaf 4407703) (leaf 139104664461493)) (leaf 455724622579)) (.fork (leaf 55794309) (leaf 99516876496949))) (.fork (.fork (.fork (leaf 4522489) (leaf 1143923699357457876775989264462)) (leaf 56630687948871)) (.fork (leaf 38655893521) (leaf 125907840344261)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 132507057627309)) (leaf 50064736314)) (.fork (leaf 53746059) (leaf 70926889607277))) (.fork (.fork (.fork (leaf 4440541) (leaf 792339655980340863884071403552)) (leaf 467537224469)) (.fork (leaf 56695539) (leaf 107211444477955)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 138005018271867)) (leaf 452637237995)) (.fork (leaf 55450203) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 4506025) (leaf 1129071441495734758279226654792)) (leaf 40133315338245)) (.fork (leaf 58384657) (leaf 124805644050563))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 136905372803273)) (leaf 434381398715)) (.fork (leaf 54696447) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 4473219) (leaf 1015176725534081272640691126410)) (leaf 476799378221)) (.fork (leaf 57449295) (leaf 117111747322053)))) (.fork (.fork (.fork (.fork (leaf 4407799) (leaf 140200686117047)) (leaf 460288582399)) (.fork (leaf 56122029) (leaf 102814740209691))) (.fork (.fork (.fork (leaf 4563499) (leaf 1228113899115955198964373520496)) (leaf 70925010280529)) (.fork (leaf 42686259806) (leaf 129207986053219))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 132505178595533)) (leaf 48051224604)) (.fork (leaf 53205321) (leaf 70926889590849))) (.fork (.fork (.fork (leaf 4440501) (leaf 742796666782183246296282071052)) (leaf 465926415121)) (.fork (leaf 56515293) (leaf 106114751766697)))) (.fork (.fork (.fork (.fork (leaf 4243821) (leaf 138004481663099)) (leaf 451026428647)) (.fork (leaf 55253571) (leaf 94018647187587))) (.fork (.fork (.fork (leaf 4489665) (leaf 1119166712108022117865006071876)) (leaf 35737953558581)) (.fork (leaf 58186665) (leaf 121510330736797))))) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 136904835670185)) (leaf 53823291506)) (.fork (leaf 54516201) (leaf 72020360470531))) (.fork (.fork (.fork (leaf 4456943) (leaf 1005271996146404660473263865878)) (leaf 473980461859)) (.fork (leaf 57252663) (leaf 114912723574861)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 139105067032699)) (leaf 457201197817)) (.fork (leaf 55958169) (leaf 100617059377319))) (.fork (.fork (.fork (leaf 4538825) (leaf 1223161534422098876556561989742)) (leaf 65427854778423)) (.fork (leaf 41206341687) (leaf 127008827564131)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 133606032564323)) (leaf 51407077454)) (.fork (leaf 53959077) (leaf 70927023743073))) (.fork (.fork (.fork (leaf 4440573) (leaf 841863304062557166928214392852)) (leaf 470624609051)) (.fork (leaf 56892171) (leaf 109411004637315)))) (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 138005287166179)) (leaf 454248047345)) (.fork (leaf 55630449) (leaf 98416693764227))) (.fork (.fork (.fork (leaf 4522393) (leaf 1138976170883411369896294056012)) (leaf 53331750412305)) (.fork (leaf 58384705) (leaf 124807791796355))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 138001260044443)) (leaf 440556167885)) (.fork (leaf 54876693) (leaf 85222285795459))) (.fork (.fork (.fork (leaf 4473289) (leaf 1049843277800734667185862017064)) (leaf 7147429601283)) (.fork (leaf 57662313) (leaf 119311441272983)))) (.fork (.fork (.fork (.fork (leaf 4424109) (leaf 140204577906811)) (leaf 462973264647)) (.fork (leaf 56187573) (leaf 103915728511021))) (.fork (.fork (.fork (leaf 5021748) (leaf 1247920940039705221736103870584)) (leaf 70926084087889)) (.fork (leaf 43488321625) (leaf 131403384938543))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h ori sub fit),(bLLLLR h ori sub fit)⟩,⟨(bLLLRL h ori sub fit),(bLLLRR h ori sub fit)⟩⟩,⟨⟨(bLLRLL h ori sub fit),(bLLRLR h ori sub fit)⟩,⟨(bLLRRL h ori sub fit),(bLLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bLRLLL h ori sub fit),(bLRLLR h ori sub fit)⟩,⟨(bLRLRL h ori sub fit),(bLRLRR h ori sub fit)⟩⟩,⟨⟨(bLRRLL h ori sub fit),(bLRRLR h ori sub fit)⟩,⟨(bLRRRL h ori sub fit),(bLRRRR h ori sub fit)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h ori sub fit),(bRLLLR h ori sub fit)⟩,⟨(bRLLRL h ori sub fit),(bRLLRR h ori sub fit)⟩⟩,⟨⟨(bRLRLL h ori sub fit),(bRLRLR h ori sub fit)⟩,⟨(bRLRRL h ori sub fit),(bRLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bRRLLL h ori sub fit),(bRRLLR h ori sub fit)⟩,⟨(bRRLRL h ori sub fit),(bRRLRR h ori sub fit)⟩⟩,⟨⟨(bRRRLL h ori sub fit),(bRRRLR h ori sub fit)⟩,⟨(bRRRRL h ori sub fit),(bRRRRR h ori sub fit)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr_0 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x1)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_0 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_0).2 = 0x4 := by rfl
theorem last_0 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_0 ok_0
set_option maxRecDepth 65536 in
private def pr_1 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x15)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_1 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_1).2 = 0x400000000000000000000000000000000 := by rfl
theorem last_1 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400000000000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_1 ok_1
set_option maxRecDepth 65536 in
private def pr_2 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x1)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_2 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_2).2 = 0x4 := by rfl
theorem last_2 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_2 ok_2
set_option maxRecDepth 65536 in
private def pr_3 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x9bc0b8821d02f609d41f3818509c6063c0fd83b3032e122c10f804103ae0ba402581d5007600f40e884990396127428682e10522089a29cc009002a000c00780070026001400882bf05860b5c162833706720b1c1f780170032009c0f281e70a0a0404222848108ae11341e5837b087e08941078289047a063c08e8185048605ec093824902e204b4109813506d20d741ab8533027a01f40788145011203dc0a5806d00e601d4077815109d6098c0b2826d02de08740bc827307ce0fc40c1827f0a72134c26a81fb07660f04245821f0446010417482db05ce012c01e849a8a73001c00983ef075a0e7c10f84c505d213c228cc003001e0ce40a6825702a6085c13283cb02ce08940b8828902f6063c0c245378006003c19c837b0792085c11282550512054c0c78265030a059c0bd81708a670044161801703ca1414080837306ba0d5c25e45358006003c0038013000a004419782bf05860b1419b82c707a2005c00c8027006a07940f381e303a61414080819f0a1a072c15981d10572075415e81d703c2122c0fd852904220904092812b026604ec0a1852b0322061c0be817302d214bc0d881a905320a4c114822707fa0fb41f282df05f20bdc16e821b0206099c0fb815501f214c410b825304ae051c09f8137025e14d429985370486047411e820f07560e0c28c853904ca054c12a8145027a04d4096824704260dcc1ae8357097914e616082d505ae005c0f2850501fe059c137853902e2087404a817b04ea0f9c05a827b043e02ac1d684d1077a10ac110849f05e208c228cc00500220b0c2828101014e02ec05a80d5011a0254067853904ca054c12d8255028a04f409a812d048e084c1b9835d09860e2c1a985190636133410c453980120b0416a82d702ce09bc0b8821d02f60f9c13d84df08c60f3c11982210632127a29bc01105860b5c00b81e50a0a04040938249025a084c09a837306ba0d5c09e84bd028a03c412a80f702a603bc132816704de05c410e827507ce0fc410f83ad09a514ce1048533020d14d6001800f05ae0cdc19d83a50682083c11e811d0486049c0968135027a051412a850b02a6029c13280b504de025410e83e709b914ce195800d041612ac11b8065021e022411d807d022a046408e8243024e142c0968145027a04d2298c009002a11b42408233087a08d2285c01105860b5c00b81e50a0a040412a825702a6051c132813f04de04dc10e812f0492084c1b983f106ba12fa297c009002a001c00983d3045a14bc11a843d0a1608cc1548471054208aa297c009002a001c00983d307aa08b401a81e303a607342438485045e08ac15782a9054114b6001800f05860d1400b801b03ca08641c684cb0106033c04480d500ce02e405d84b1096a12f41df81e906de12ba295c009002a000c007800700260ce41e983d5045a00d40f181d3039a14ac21e8235090e1214241822f04560894157828b0552068415081b1035114ae00480150006003c003801306720f4c116850b04660aa4238846f04560894150828b036206a40d04529800e004c1e883d307aa08b401a81e303a607341f583f3083608a4115822f05320abc0d882a90541149e195832f0246090c08f8211047e0d1c1a481150412082c11d8107021e08da292c32b02160424083820b0662082228fc003001e0ce41bc83c7042e089412a828902a6063c132818502ce05ec0b845238006003c0098011065a0cbc1618339002e07941a1837b0792083410b82250512063c0c2817b02e2059c132815304aa051409e8135025a049c091811f0a4608441eb83d9068e08240838237021e08ec08a81190a3e047410c81210722133412380cf0426035405d84bc8a470044161801703ca141408082410486091c08e82130232146c1b4835d022a086411d84cd021e033c11b80d5020e02ec104835709791486001800f066e0ce412f8521041e08fc08f8245025204bc09b813f028e053412b825d042e05741e58167044a05c4144817b031e0612290c003001e0ce41bd83c9042e089412a828904ba063c0ae818502ce05ec0b8451f8006003c19b8119047e047410781210a2604940a1812b027604ca28ec32d022208e4087820d046e0ccc08382088a37000c0078337022e08f408d820f0482144c0928143025604ec09945158006003c197833706820d241cc820f0422145410d45198a12145e00282bf058e141407f82c903a2143c0ea82f303b6123a286c22d038a0aa428645158006003c196833906ee0f1419a8331042e089410682090512041c0c7810b030a04340bd823902e2044c0b3823d04ca04740a9824304aa049c0a2812d027a04d2288c009002a000c00783450906120425b450d800e004c1ea822d0a1a08bc15682a7036e06c428845138006003c19c837b0792085c11282530512096c0c78265030a059c0bd81708a23001c00983d107a6069c14c81af04520a7c1fb822a8a1f002400a803503c6074415c82bd0466122411a450d800e004c1e883d3083e1084114822b05320a840d8450b80120054003801307aa00d40f181d3039a071415781cb045e0ae423982328a130024001800f000e004c002801106720f441e983d507f20c5c25184a5008e012c01f45078012001c009800500220afc16383d107a6141407f82c9009a013c24783f9062e128a282c0fd01f5) (ReplayFast.packedGroup 6 0x11bc2418459089e06b4117822b053a0a9415581c9039e14840eb848b05ba089c148850d0396074415c82bd046610f411a4521801200540ea82bb056e08d421e82328a63002400a8003001e001c0098005057e0b1419c82c707a60f5400c822d03ce115c22683cb045e08ac1128287033a06940d6829d054a0aac0e481cf0a66072c2868291044e0b7424581d703aa0aec15b85308a6700d40f181d105720af42984529800a0afc16282c7003208b40f38297053206bc148829f044e0a9c16e82ad0916072c0eb81d503a114de001800f000e004c002832f057e0b1419b8339058e0f441e983d5003208b40f38119023a0484092812b026604ec0a18537041e149c11f8127023e04b41228135042204f41f583f3083614a40a28229045608bc0a5853302a2063c131818502ca05ec0b7817102f2059c0c18265031a054c12a821707960894143819d05220a5c11381af05ba0a7c24582a703ae0ab40ea81d1039514de001800f000e004c002832f057e0b1419c82c707a20f4c1ea8019045a079c1bd83c90a6e085c112814504a604f40a8813504c604b40b2812702de090c0bc821103060fac1f9841b0a520634114822b045e0a1c0ce8291052e089c0d782dd053e122c15381d7055a07540e881ca8a1f000c007800700260014196832f057e0b1419b8339058e0f441e983d5003208b401a81e703c6074c0e683ed07ea10741cb839b073a08a4115822f041208341088533055e041c0c782a9046e0614150810f02f606c411d8171053204540b3811902ba04740aa82430a1e049c0a3812d027e04d409b813d025e05140948245023e08fc107837b0792085c112825502a6056c0b2816f02f2060c0c68287033a0a4414b8227035e0b7414f848b054e075c15681d503a2072a29cc00700260044196832f05860f441e983d50a0a04040f6810503ea14e410d83ed07ea10741cb839b073a1484114822b045e0824106821106d214440838213029208dc0a0810f027208ec09881150a760464121811c8a73000c007832f066e14e41a1834b0a3e083c1088145047a04f408e8135048604b40934539865a083429c8209020e08dc087823b022a046408e8121024a144c0958143027604ca290c003001e001c0098011065a0cbc161833707a20f4c1ea822d006a078c0e981cd0a0a04041f683f5083a0e5c1cd839d045208ac1178209041a084428882af020e0524154823702820a840878139036208ec0988299022a046408e8243024e14ec0968213026a0dcc1ae813d028a1484299818f030a05ec0b8816702ba05542878147027e04dc0978129048a047c11f820f06f614b410b818d04aa060c0a9817902b605bc0b2450f8006003c19c822d006a078c0a6825702a6085c0ad83cb02ca08940b7817903060634143819d052e06bc14f82a7055a072c0e882b9057a14c2299c009002a000c0078339051214cc24182248a5b000c0078011067208b4282810107060d941e4852d044a0a1c0ce8291052e089c0d7830906360a7c28782a703960ab229dc003001e0cdc19c8249049604bc1228137023e04fc11f8147041e0dec1e48217044a095c1448155031e05740c2816702f605c2288c009002a053c12c8155042e057424081670a6605c40c7818502f5144e0098011065e0b0c282810104ce055428c8147027e04dc09781290a260da41eb82130a460842289c003001e001c0098011065e0b0c19b833907a20f4c1ea8017045a00d40f281e30a0a0404289820f047e149c08f8127049209140968213042204d41b9835d07b20fac1f9841b027a12f4114822b045e051403e814b0112054403482630a2205940b7817903060634299818f030a05ec0b8816704ca054c12a821707960894143819d052e06bc14f82a7055a072c0e882b9057a14c2299c009002a000c0078339045a00d40f1819705120674112829708de06bc14f82a7055a072c0e882b9057a08cc21e82348a27000c00780070026004419782c306720f441e983d5045a1414080838306ca0dec1e485130a6e085c112814504a604f40a8813504c604b40b28127048e05bc121821302f208441b9835d03060fac1f9841b0a5214b40c68229045608bc143819d05220a5c11381af06120c6c14f850f054e072c156453980220cbc161850502020d1c1cb821104360904133812502aa04ac099813b028614640a3813f026e04bc29c821704a60544131816502de05e40c1818d0a46084c1b4853b0a65148e001800f066e091c124812d048604d408e813d047a051429b820e8a770054001800f000e004c00882c305ae0ce41f78505020201f40538089016a01a40398079011a023c04a809b0a760eac1c18365079214dc112814505120a1c09e818f033a04d40c281a5025a05ec0d6824702e2084c136837306ba0874291850709d6114c22884c28a0f005400985050202117422d84c68a47002400a80070026001400882c707a20f4c1ea8021045a141407f810107fa0fdc20f83e707e2130c115822f09da0e2c1a9829d0876119c29182a50a0207c416982d1055611fc28385090a2e015c158805504620c0424b453b80120054001800f000e004c002801106560afc16b82c5066e0ce41a282c707a60fbc00c802703ce083c25b823d089211642278447023a13ac12183fd024e04b409a813d028a09540a9826502ce)) (q (ReplayFast.packedGroup 5 0x6a414c817d052608a40b9822707fa0fb41f2816905ba0bdc17c821b0206099c0fb815501f2095c0a3813f026e04bc29a833d067e0d0c19a820f041614740898527024e09240968213026a0dcc09e814504aa142c0a980a701ae099405a80e902ce09bc04d80df02e20874259817b07ce0fc41de827b09da0884211849e8a6b0cb4292810d0a2a083411c8113022e14d408d451580120054001800f000e004c002801106560cb419782bf05860b1419b8339058e0f441e983d5003208b401a81e703c614140808525021a066428a81910416061c28e817d022605cc08b81690236057c0ab853901f207dc081850f0436099c0aa8519028e04fc09b812f025214440c7818502f605c40b3826502a614c410b8255028a04f409a812d024e14ec2938225041e0e0c1b28343041a14dc08a823b021e08dc0838209068e0844120852304860494109811d02560da41b9851b026604ec0a1825302a2098c0b2816f02f2060c0c68287033a141c1158471090a10841fb822f04520a5c0d781b5054a0aac0e481cf0a42075c24582dd044e0a442868299039606c40e882b9057a14ba283c0070026001415f82c5058e0f441ea8019006a079c0f185070396074415c81d5057a14bc0eb81b1091614a416e822f044e107c14882990451141e0038013000a004415f82c5058e0f5400c822d03ce071428682a905220a8411381b105ba14a4245822f0082141c025808f007e02d428980a904320e3c1c684ca8a63000c007833706f614c4107818d0a4e060c0938179025a05bc09a8165027a098c0a28151029514a6001800f000e004c0028011065a0cbc15f82c305ae0b1419b8339058e0f4400b801903ca079c282810104aa051409e8135025a049c29d82250a4e083c1c18343041a14dc08a823b021e08dc0838209068e0844120852304860494109811d02560da41b9851b026604ec0a1825302a2098c0b2826d02de08740bc827303060634143819d0a5208a41fe83e707e2147c0e5850d0522089c16e848b0082012c01f851304320e3c1c684cb097e033c06a80ba8a270024001800f000e004c19c83d307aa0c2418d84a48a3f001c009800500220afc16182d7058a0b1c1e880170032009c01a81e503ce078c0e985050202074415c81d503ae122c0fd82d905ba087c11383ad0522134c28680ab01de0acc05a80f7013603c427684bf08ce10ec1c7823304620c3c10c4527865a0cbc11e811d0486149c108834b041914ee001800f065a0cdc1e383c9041a083c293811d0479144600480150006003c0038013000a0afc1628339058e0f4c1ea8019045a00d40f381e3032e0a240ce8225034a) (q (ReplayFast.packedGroup 1 0xcdc16383d1002e006401a81e503ce078c28280ff020214940868515033e14340e581d1057214cc0ea82bd042e075c0f0852b0a5e122c0c881b1030e) (ReplayFast.packedGroup 0 0x6003c0038013000a004419582bf05820b5416182d7058a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_3 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_3).2 = 0x10001000100002000000000000200000a00010080000000040400800181020268 := by rfl
theorem last_3 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10001000100002000000000000200000a00010080000000040400800181020268 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_3 ok_3
set_option maxRecDepth 65536 in
private def pr_4 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x6c415081bd055a0acc118843b086610ac27684b5013602d405145218002002c001800f000e004c0028011065a0b0c162833706720b1c1ea8017003207940f3850501fe0404164850b022614241178127048e090c109811d06e6046411e8115041e0e0c1a183c9041a089411d810f046e041c104851f02e205ec0c2818f05120a4c0d481b1054206f415681cb03a207540eb81db0916123c1758353020607dc07c835706ba12f426180a7016a023228fc01105860b5c00b81e50a1e059c1368265043a096c1f88219071a0e3c26584bf019e035405d45198002002c001800f000e004c19682d7066e0ce41ea850b02261424117829b0526144c0c7818502f605c40b3815d02aa146410b8257028e04fc09b812f0252091408f851b02ca09b40b7821d02f2060c0c6851d022a147c15681bd054206c414c8291050e08941e383c9041a083c11d823d021e047411b8243020e049c104812d072e04d410d813d04ca05140a982548a3f002c001800f0026001400882c305ae0b1419b82c7002e0064013803503ca079c0f181d30a0a0404285811303960acc0e8823103aa0af4214842b03ae08d424581fb05d6040c0fb80f90a3e09540a2813d026a04b409382470486084c08e8369085e0d7411e84bf041e03c428880f7043603bc1ef83e109a5147e005801300220b5c00b81e50a0a04040a9825d04ca086410d839508ea0e441ef83e1099a134406780d5017d1476001800f000e004c00882c3066e0ce41ea8017006a07940f181d30a0a0404284822f023208fc08e820f04860e0c1b283c9024e0924112812d04260a1c09a8373052204f414c814503620954150825d037a0864156838d071e0acc2658231019e10ac06a80b90969146e000800b065a143c0a8815b04c6054c10d8255072e0e6c0a28209041a04f40838135046e04b408781270476090c08a811d023114660058009002a000c00780070026001400882d7058a0ce416383d5002e0064013803503ca079c28281010a1208bc287815102b2058c0b681770302062c221844509020f2c11a8225057a0a140e8828f03960a5c15681af037a0a7c15081bb03620aac14c81c905620a440e78231050e0aec214818d03ae060c245817903f60bac0b7810302ca09ac0fb815b04c6087407c825b043610ac10c83df07c20e4426884cd017e035406745178002002c00480150006003c0038013065a0ce41e883d307aa00d40f181d3039a142411782af037e143c0a883eb07e60e741a3834b045208ac10d8209041a0a8c13181070366059411b829b02de043c14981790476060c08a818d023204740908513031e06140bd817102ce09940a98515042e12041e58235044a0af414381d10522072c14c82ad036206f415045158006003c19b851104aa083c0a2823f027a047c09a8123025a049a289c009002a000c007800700260ce41ea80350a1208bc0cb82890522089414c8483036208d415082bd037a07440e582ac8a23000c00780070026004416182d706720f5400b803503ca078c0e9850502021424117850f07060d941e4822505120a1c0c78291030a0a640bd81b102e20a840b3826d037a099410e82ad02a6096c1598255043208c40a28393071a10ac09e84b5026a02e409680d5048e033c109838f0995143e000800b0006003c195832d065e0cdc0a58145027a04d409681270246047c286820b0a1e08441a3834b041208340838237021e08ec08a8119047e0474107812106f6049410b812b04a604cc0a1813a8a1f000c00783370a16044c08b811b0482090c092811d025608f4099820f02760dec0a18253042d1436000800b0006003c19783370a16044c1a08349041e084411e824302391426000800b00120054001800f000e004c0028011065e0b0c16b82c506720b1c1e883d3002e006401a81e503ce1414080850b0226045c08d845d08be11cc243845908ae107420d841f0842089410b821b042208a41158241024a04ac099813b0286094c0a8826302ca05bc0bc8183031a0a1c0ce8297035e0a7c0dd81c1038e142421e8313061a0c2c11a8227057a0a440e88299039606c40e282a1037e06f415181c303660724158829b039e08c414982bb08520a240eb818f09160614175817b020605c40fb816704da03e4132821d02a6096c2158255043213fc0a2839101ce04f4074813501ae04b4123821306d210bc25f45098012000c007800500220b0c16b82c5068a0b1c00b8019003600d40f281e703c6141407f81010a1208cc0df82b9056a0a8c0d9829b0a1a08d417a8325063e0c74193822705220a4c14c82890362063c1508185037a05ec0e1817103920ac40b3826d056e08c4132821d03aa10a40a9825b0856075c0ec8255043213fc245848d028a039c07982eb03d204f407480f7020604d406b80eb03ee04b425980f9048e0d9c1c88213085e12fa286c005058a0b1c00c803503ce0af415d82b703ae072424581c305da06f411382a1052206c414c450b8002002c195832d0222043c285810704120cc4199820b041a042411c810c8a170004005832b065a042c11b810d041608e419a820c8a13002400a800700260f5401a81e303a607340e282af039608bc15c84730465141e003801307a20f4c1ea803503c6074c0e683ed07ea1074114822b045e0a6c15781b3037e0a8a282c0fd01f5) (ReplayFast.packedGroup 6 0x40058009002a000c007800700260cbc19c83d107aa00d4284822f0a1e054428b826302ca05bc0bc8183031a06541478523064a14340e582ad037a0a840d881a90526147c112846f090608cc11a82bd056e072415581bb053e06bc0d38297052208a40cb83eb031e08440c2852102f6054c0b8816704c9147e000800b00120054003801300220cbc1e883d5006a1414080850b0226045c08d8509045e143c28b828705120a440c781a7053206140d7822902f60a7c1f583e502e206ec10881670556090413281c902a6096c10c8393072a147c0968135027a051412a821708da12041198235057a0ada286c009002a00d40f1851703a20ae415e8233091208d2291c0010016002400a8003001e001c009800500220cbc16182c5066e0ce41a282c707a20f5400b8019003600d40f281e703c6074c28281010a16044c08b811b0a1208bc28785170a320bd4193852504ca054c12d821907260e5429181b1054206f415681cb0566074415c823103aa08cc0eb81d908de11b4232848b091a089410b82eb03d20954081814503ee04f407c8135072204b4093850d0a2208a41f583e5042209041218247023a084c11e8431041e12fc1b2838d01ae12c407480de8a2300040058013065e0b5c14d82930512063c0c2817b02e209b410e842b0a2208441eb85148a23000c00783370a16044c08b811b0482090c288811d047a083a28ac0010016000c007801300220d1400b81e50a0a04041ed834b098601fc0468089016a01a405184b706ca12ca291c0010016000c007800700260cac196832f066e0ce41e8850b022606a4149852304520a641488287044a0f1c1e283c907961484106820b041e085c108823d068e04741048121020e145411b81150476043a291c0010016002400a8003001e001c0098011065e0b5c19c83d107aa00d40f185050202142c089811702361424117851707fa0fac1f2821104821484112828705120a440c781a7030a06bc0bd829f02e206ec13682ab043a0f9c28f812d026a04f40a28255042e11b411982b9056208c421d842b086613b427d809b016a02ca28fc003001e0b0c19b850b0226049c12382430426047428f823d041d1486001800f066e142c08983c90796083c10b823d04aa04740a28243027a049c09a812c8a4b002400a8003001e001c009801105ae0ce41e883d5006a078c28281010a1208bc28b816702e205ec0c2818f032e0a440d381af053e06ec1558525055a06f415081b103520a64149822903320a241fe83e5032208940c3846f02fa08cc0b982b904de0ac410e8231085610cc1f38429087613ec27680b3016a026a292c009002a000c00780070026004416b833907a200d40f181d30a0a040428b81cb05660ae41188233085211bc2328469044a0a2c14481910526061c14d817d045205cc1f2826f043a10ac21983e709f613b405980b5013514660048003001e001c0098005058a0ce416383d307aa00640f38517094a00fc02580410092122c17684a88a2f00040058009002a000c007800700260014008832b06720f441e983d5006a078c0e981cd0a0a03fc0808509045e0abc0df843d06260c34185831705e6089c28b820b06ee0f141cc850d042e089410d8127025a04d409e814504aa054c132816702e205ec0c2818f05120a4c28c822b054606cc0d5829b052a08a41fe83e50a4914660048015000e004c1e883d5006a1424117848507ee08d411482bd053607440d981cb03720ab40de45178002002c00480150006003c0038013000a004419782c305ae0b1419c82c707a20f4c1ea8017003200d40f281e70a0a04042858113022e046c284822f0a1e145c10882410a3208ac2298485089e11341fa83f708a208d41128217043608a415e851b03a205940e5816f055a05e40de8183037206340d9828705360a441498299051206c40c781b7030a06ec0bd82ab02e20724158816704da073c1188265043a0aec214815304b6075c12a8219091605141ca82eb027a040c09a81f7025a03e4123839104260da421784c3097e023405a80a68a330054001800f000e004c00882c3066e0f441ea803503c6074c0e685050202142c0898509045e0abc0df850f02a20a8c0d981ab052a146411483fd07da0f9410d82630a4204b409a813d028a148c107823d023a090c292826502a6096c0a682550432051c10b8393072a04fc222843f026e04bc1248213071e130c266808d016a02a2292c009002a000c00780070026001416b82c506720b1c1ea80170032009c01a81e503ce1424117816702e205ec0c2818f032e0a440d381af053e06ec15581c9039e149415681bd054206c40d4829303320a240c88225030e1124241844702fa08d40b982bd057609bc0e881d7043a0ac424583e7046207ec17584db086610ac26b8095016a02aa292c009002a000c00780070026001416b82c506720b1c1e880170032009c01a81e503ce078c0e985050202072c15981d10462075415e843b03ae08d4245848303f608941458191030e05f40b9826f043a0f9c219842b09ae13b405580b50135148e001800f000e004c16b833907a20f5400b803503ca078c0e9850502021424117836506f60f2410b822504aa0a2c0a9819104ca061c0b3817d02e205cc0bd816904de0614133821d031e09741f3828904320a4c1c9838d0352)) (q (ReplayFast.packedGroup 5 0x2400a8003001e001c009800500220cbc16182d7058a0ce416383d107a60f5400b8019006a07940f381e30a0a04042858113022e046c284822f0a1e054428b8519044e148c115845308e21214227844d07ea0fcc1fb84510466089410b821b042208a415c82630482072c0b282ad02de06f40bc81b9030606cc0c6829b050e0a4c14882890532063c0d88185036e05ec0dd81710556059c13681c90562099410e82b702a6096c0ea82bd04aa075c11a814509160c9418e813d05d608c410c8135020610a41ca812d03ee091c07c821307220da421784c3097e023405a80a68a47001c00983d5006a078c0e981cd0a1208bc15781bf0a32089c15181b30356148a28cc31f060e0bf428c45238002002c00480150006003c0038013000a0cbc19c82c707a20f4c1ea8021006a141407f81010a1208bc28781510a2e0a54291831d060a07c416982d1094a1434292803f0396057402582ad02aa010c0de849705420dc40d881a90526144c10883eb073a08a410d829904c60a440b2816f02f2060c0c68195050e0a3c112829708de120c0d78233046a0a7c15e81bb056e072415545138002002c001800f06560cb419c8513044a0f1c1e285210a3e08341058153022a099411d821b021e0e5c11b81070411144e003801300220b5c1e883d50a0a0404284822f0a1e0544144818f030a05ec0b8851304520ff41f683e50436098c0b2826d02de08740bc83e7030606341438291034e06bc14f81bb05560ac4118843b086610ac27684fb013602d405945138002002c195832d0a1e054414c8291050e06340c1817902de0594131821b072e0e641cd8209041608340838513046e045411d810e8a4700040058003001e001c009832b065a0cbc16b833907a2148c10d83ed072e0e641cd839d0a0e08a4104820b041a08441498107046e043c11d81150a260c94292815d02aa147c1128289031e06140bd81710a22085c12b851b028e0594136813f02de087409b8179025e060c094818d048a047c28e451180120054001800f000e004c19b83d5006a078c284822f0a2e11b41bd8233041e0ae411f81cb023e0ab412281bd02520a8409781b1026e0a6409f8291028e0a1c0a6818d02a6060c0ad817902de0592289c009002a000c007800700260ce41ea80350a1208bc287815102b2058c0b681770302062c28b850d0a26072c0c782ad030a06f40bd82a102e206c40b3829902ba0a440aa851f044a0a14143828f031a0a5c0c181af02f20a7c0b781bb02ca0aac28d81c9042e11b42408233046a0af415b451f8006003c19b83c90796083c10b823f04ae047c0a38245027e04a409b812e8a47) (ReplayFast.packedGroup 0 0x10016)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_4 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_4).2 = 0x10000000100002000000000000200100200020080000000040400800181021260 := by rfl
theorem last_4 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000000100002000000000000200100200020080000000040400800181021260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_4 ok_4
set_option maxRecDepth 65536 in
private def pr_5 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x57e)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_5 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_5).2 = 0x2220 := by rfl
theorem last_5 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_5 ok_5
set_option maxRecDepth 65536 in
private def pr_6 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x2ac05a809a8a37002400a8003001e001c009800500220b5c19c83d106a20fec01a81e30a0a040428f8325087a06641448191044a061c237817d046605cc15c826f0562087411883e7085210ec215843309f613b405980b50135145e00480150006003c003801306720f5401a81e30a3e0c7c21e82270a1206fc286822f05320a6c0d8829305420a240de8225055a11bc0e582b90465147e00480150006003c003801306720f441e983d5006a142c093812d026a04f40a2851f044e145c189830b0a3608bc243845908ae107420f8421046a089410b821b045208ac15e825503a2054c0e58265038a059c0df8171054605ec0d981850536063c14982888a37002400a8003001e001c009833907a20f4c01a81e303a6073415781bf0a3608ac15181b303560a5428c818f030a05ec0b8816702ba055428783ed0a2608a4094812f026e04fc0a3814d04ae054c10b815b09020f2c0b28235044a05bc15e817903a2060c0e5818d055a0a1c0de8291054206c414c450f80120054007800500220b0c16b835b06a20df400b81e50a0a04042858127025a04d409e81450296054410d826304ca09b40a9825b043a053412a8219028e085c1c9813f088a115c09b84cd025e033c124850f01aa084c05d83f1097d1466001800f000e004c19c83d10a16049c0968135027a05140cb8291034e06bc14f81bb055607240e785190a0e0a4c144851d044a08a41e583ed042e086c12a826502a5141e0048015006a142c093812d026a04f40a281a90a0e06c410d82a104ca06f40a982ad04aa072c10b81d109020af411a451980120054001800f000e004c002801105ae0b1419c82c707a20ea41a883fb002e009c01a81e503c6074c28281010a320a4c0d4829b036208a415081bd055a072c15981d10462075415e843b03ae08d4245848303f608941458191030e05f40b9826f043a0f9c215843309ae13b405580b50135146600480150006003c0038013000a004416b82c506720b1c1e883a907f6005c013803503ca0664144851d0322089411481870892120c223817d046a05cc15e82bb04de07440eb821d0562122c1f3823103f60bac215843309c6135c04a80b50155146e00480150006003c003801306720f4401a850b024e04b409a813d028a1214227844d07ea0fdc11a8225042e086c11482bd04aa07440a981cb04ca0ab40b381bd02e206e40bd81b3030a0a6c0c782930511145e00480150006003c003801306720f441e983d50a16049c0968135027a05142848517037e072c286822f055a06f40dc81b30a3608ac227844d07ea0fdc1128217043608a412a829b02a60a4c132828902ce063c0b8818502f5146e15081b103520a4c28d85190436063c2898185025205ec0978171026e059c09f815d028e05540a6825702a6085c0ad851502ca06340b7818302f1147e0048003001e001c009800500220b1419c82c707a60f541d482ff061a122c2528041009600fa28ec009002a000c0078339006a065c1448291044a0a6424181b1046a0a8415e81bd03a2072c156451b8a16049c0968135027a051428d851902a6063c132818502ce05ec0b8450b8002002c001800f00220cac196832f066e0cec1d5820b041e142c089823d023a048c121811f042208fc1a3834b022a082410681070476043c11b451b829609540a8821704c614540b2818d02de060c0bc451980120054001800f067200d40cb8289052208940d3846f090606bc1198235053e0af40dd82b703920aaa28bc009002a00d40f181d105720af411984890469145600480150006003c003801306720f4c01a846d090211341e58233046a08ac11282bd050e0adc14881c9034e0aac0d781bb053d144e000800b0006003c008832b065a0cbc19b833b0756082c107839707360e74104820d0422041c1228237023e043c11f81150475144600580150006003c002801105860cec1ad835106fa005c00681e50a0a04040a9825b029a095410c8147042e0e4c09f844506f204dc266812f0106033c124808901aa084c03280bb09560d5c25e450f8002002c001800f00260014008832b065a0b0c19b833b07560d6c1a8837d002e082c10781e50a0a040428783d9068e0d2c104820d020e08dc087823b022a08fc08f8123024e09240968213026a0dcc09e84bd028a02ec0a580d504b6033c26682188a1f00040058003001e001c009800500220cbc161833707de0eac1ad837d041e1414080850b022608f408e821109d6090c0398127049202240968213010604d41b984cd027a08640a2825b02951436000800b00120054001800f000e004c0028011065e0b1419b8339058e0f441e983a90756083c2858113047a04740908125025604cc09d814308e6121c22c8457083a106c20f84210466089410b821b042208a4115825304860a8c0a881270366098c096829b02ca04d40b7813d02f205140c18255031a054c1438265033a059c14b8171035e05ec14f81850376063c0e08289038e0a4c15a822705fe0c7c245823503ae0aea285c0010016003c195832d0676082c084810d022208e4087820d046e0ccc08382088a13002400a800700260f5401a81e303a607340e282af039608bc15c84730465141e003801307a20f4c1ea803503c6074c0e683ed07ea1074114822b045e0a6c15781b3037e0a8a282c0fd01f5) (q (ReplayFast.packedGroup 4 0x147c18f831d087a089c28481bf0a1a08bc28d815d02aa14641158505031e06140bd81710a1e0fb42898229025204bc09b813f028e053412b8153042e056c23683cb02ca08cc112816f057205e40e58183055a06340de828705420a440d882988a0b002400a80070026001400882c5058e0f441e983d5075214142858127025a04d409e81450296147c18f831d087a089c28481bf0a1a08bc28d851904560a8c0d981970522069c28b81af04520a7c1f683eb0376086c15582650392054c288825501f2085c0fb846d020608cc17582b70916075c0ea45198012005400380130a16049c0968135027a051428d844d07ea085c10d825504ca054a28dc009002a000c007800700260ce41e883d307aa00d40f1851f063e10f41138509037e1434117816702e205ec0c2818f032e0a440d381af0a3608ac238844f07ee08cc112822905720a240e58293055a0a6c0de81b90365146e00480150006003c0038013000a004416b82c506720b1c1e883d507520d441fd8017004e00d40f281e303a61414080851f064a0c7c21e82270a1206fc286822f05460a7c0d981bb03560aac14a85170452146c14981a903620a840de82ad03960acc0e882b904620754119843b03ae11bc245822503f60a2c0c8818702fa05cc137821d07ce10ac21984d709da) (ReplayFast.packedGroup 0 0x2400a8003001e001c009833907a20f4c1ea803503c6)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_6 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_6).2 = 0x10000000100002000000000000200200200020080000000040400800180021260 := by rfl
theorem last_6 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000000100002000000000000200200200020080000000040400800180021260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_6 ok_6
set_option maxRecDepth 65536 in
private def pr_7 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x57e)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_7 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_7).2 = 0x2220 := by rfl
theorem last_7 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_7 ok_7
set_option maxRecDepth 65536 in
private def pr_8 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x4fc074813701ca04bc2658249071a090c107811d04791486000800b0006003c003801300220cbc19b82130a0a040428b81130a0e066c0c9818902fe05d40b583950706148410c820f07ea0fcc11e821b0422047413482430a3a09240a6812f028e04fc09b450f8002002c0048015000e004c008832f0426141408085170226045c08d85070336064c0c4817f02ea05ac287844d07ea0fcc28c8217043608441ca826904820864123851d025a095409a81450279143e000800b0006003c003801300220cac196833706720d141e883d3082e084c28281010a0e08ac290850f044a0a2c0c8818702fa05cc0b4815f02ae147c10d82670a360f5c1ed83eb068e0d241a582290412082c1068107046e043c11d8115023204740908247025a04d409e8145029614a410c840b0726133404180a9011202d4034808d09860eac10784b70a4a144c124818f025e061409b817b027e05c40a38167029a09940a9452984b60974132825502ce085c0b8851302f6063c0c2451b8002002c008832f0426145c0898117023608441208247025a04d409e81450a12146c12e840b0431147e000800b0006003c003801300220cac196832f066e0f44109850707da0e5c1cc839b073a08a4104820b041a08440838237021e08ec08a8119023a149c0a48141027204c412582450a22047c12f823f0432083c205851e8a4f053c12c8155042e05742898167031e05c40c2817a8a1f00040058009002a000c007800700260cac196832f066e0f441098517022611bc24183c7078a0f241e5820d0416083c10b823d023a0484123812d026a04f40a282550a2a072c15681bd054206c42928249025e04dc09f814704ae0554287821b07da0e5c1ce82290412084414c8107033e08dc0cc810f032208ec0c3811502fa08fc0b9811f02d209140af824b02ae04c412c813902920502287c5070336064c0c4817f02ea05ac134850f04cd1496000800b065e048c121811f042208fc1a38115041208ec083810f046d143e000800b000e004c008832f05ae0f4420b85050202141c0cd8193031205fc0ba816904e205cc10e817d081a061c0c88199033e0a6411483eb082a084428e821908160e4c26684f301ca03a406e45158012005401a81e303a20ae415e8233087a08d2290c00100160054001800f000e004c002801106560cb416b833706720fbc20b82130a0a03fc08085170226141c0cd8193031205fc0ba816b08860df41ca8381070e0e0c10b82190a46083c05a823d012a026408e8121048e04b409a813d028a095412e852102d209c40b9821d02fa10340c381910516089422483c7078a111c272820d04160f7c1f3821b09d609a41a3851504120454083823b021e08da283c00700260f441e983d50a1a06cc0d581a1053608a41fb841f0456141c117450d80120054003801307a60f5428681bf054608ac24284210a1e08ba291c003001e0d1400b801903ca079c05180a5097612c2290c00100160cac196815f04ce145410d8115072e0e641cd820904160834083823b021e08da28fc003001e0ce400b81e50a0a04041b283c9044a0a2c0c8818702fa05cc0b4815f04be08641c984cd071a033c25880d501711476001800f066e0ce410985170226097412f826702d205cc0be818703220a2c11283c90796083c10b823d04ae04740a38243027e092409b812e8a13000c00783370426145c089814d04aa051c10b813f06f604dc107812f047a0924121811c8a37054c28d82648a0f000400480150006003c00282bf058a0d141638019006a079c0f1850501fe0b240d082950352089c0d882a1037a0ab40e581d10572075415e81d703b2076c245850705ba0bec28482350206123424481f7046603e41798355091d146e003801300220b5c1f784170a0a04040b4826f04ce087412e840d04320e4c266808301ca0224074807301ba13ac20a84f28a3300040058009002a000c00780070026004419782d706720f441ea84170426141408085170226045c08d8455090a113c226842107ea0fcc1fb8225042e08bc10d821104520904123812d026a04f40a2825502a6099428781b3053606841458191030e05f40b9816904de099c10e825d081a08642058393099a13d407280e901b9143e0048015006a14340df81b90a1e06f421e82ad046a072c15e81d08a2f0004005832b065a145c1058335066208341048239020e0434085451782120434000800b065a044411c810f041a08dc1998107041114360048015000e004c1ea803503c6074c0e681c5055e14340e5822f087a074424382bd0469145600a8003001e004419b82130a0a040422183950706085c10c820f04be08fc12b811f028e048c09f8249026e04ba289c009002a000c0078339006a078c236848107960894144819f053206c415081bd055a072c0e882b9057a08cc21e82348a23000c00783370426090c1228249023e04bc11f8137041e04fc1bd814704ae085a287c009002a001c00983d307aa00d40f181b9054606f41158471084208cc11782b903960ab2286c009002a001c00983d5006a078c0e981cd038a0abc0e5822f057211cc119450b8016004c008841707ae0f6c26145098012000c00780070026004419c83d107a60f5420b831709461294023804b007d141e0048003001e0b141a282f5064e1232282c0fd01f5) (ReplayFast.packedGroup 6 0x8f408e8121048e04b409a813d028a146c0a9826502ce05c40bd8185031e14a410b8507044a11bc2418459078e0f1428a822f041a082c0e58525055a09240de812f054204dc0d8813f0352051c12b815504ce05a428f8173081205f407c818703ee064408181990526089c18d85188a0f0004005800700260cbc1e883d50426141c14582890322067c2908187045e05f428e8173045205a41f582670422055412182570492051c097813f026d14a600480150006003c003801306720f5401a850f08da120422b83cb0a2a08bc11281cb05120ab40cf81bd034e0a840d781b1053e06a40dd82930556089c0e4831b061208d411982bd056d146e000800b0006003c195832d0426053412a8147042e04fc1bc8377026e0834105812f0492149228ec51d033d142e000800b0006003c003801300220cac196833907a20f5410985050202141c1d5836506860d041bd83c9041a082c10b8225051606440c3817d02e605a4133815504ae051c09f8137025e092428583eb08360d1c114822f0412041c11b810f0476045408c811d0242091c0968135027a051412a815304ca059c0b8817b030a063c144851d033d142e000800b000e004c0028011065e0b5c16282c707a20f5420b8021005e084c28280ff0202145c08981170236143c0f882d305a208441208243048e04740968119026a045409e823b028a093c0878255046e054c08382650412059c137839702e208740bd8275081a061413d818f05020a240cf8521045e147411483e5082a0f9c285840901f207dc081851b0a520dc42128375092e13b410a804301360b9402580b5007202c4248820309ed146e00080150006003c003801300220b0416a82d7058a0d141e88417002e00ac01681e50a0a03fc080850f05a601ec05180b901be146c04480b501aa03a410083cf08c601e404d80d101b2088428084ed09ee134c26b842308f60f0c0ff849f043e088c02282db009600dc24645298002000c0078005057e0b5c1628345058e005c00c81e503ce143c16984b109660f341e082230a5202d405584d3075a087c16d82d9091a122c01b804b008114a600a80070026004416b83d1082e005c01181e50a0a040404980950136027427284ed03e6119c26c850108f60eb427b84d301a2035405f451b80220b5c20b80170046079403d80a30172037c04480b501aa03a4038809501a2036427284f709a607cc20284d88a3300040048003001e001c0098005057e0b1419c82c707a60f5400c81e70a1e0c2416e84a5091600fc02580408a17003c0038013000a00441e88417002e079428280ff020213cc04280b101a2022405a80d500d6023404a809b0172130c2768353098210940f684b1020a0f340fa84de8a3b002400a803503c614340d9850f05360a6414981b1044e0a8418d8309037a0ab40e581d105720af41198489046914860048015000e004c1e883d3006a14340d9850f08e6121c20f8421045208ac14d8299052606c411382a106360c240de82350466070c15e82b70391143e000800b00120054001800f000e004c008832f066e0ce400b821303ca141408085170226045c08d85070a1e116422b841d0836089410b821b04220a2c1208191048e061c096817d026a05cc09e8169028a099c12a815504ba095c10c814708160e4c1ca813f026e04bc1248243023a08f41078365071a132c25880cf01aa02e2287c00100160054001800f000e004c008832b065a0cbc19b83d307aa005c10981e50a0a0404117850f088a085c290851d04360fd41cb839907360e741158209041608341088107046e043c11d8115023204741218249025e04dc09f814704ae142c10c840b0726147c0af815704b205240a081390262092c122811f047e083c1b2838d099612c406780d50171142e001800f066e0ce410985070336064c0c4817f02ea05ac0b0826104be09640af814902d205040b9813902fa04c40c3824b03220914145811f044a08fc1e4820e8a3b00040058003001e001c009832b065a0cbc19b833907a6084c283819b032606240bf817502d609a428e821107e60d1c1a4834b04560824105820d020e08dc087823b022a046408e8121048e04b409a813d028a0954285821904be097412b8267028e05a409f8173026e05f4097818704920644292828b041e0f24112450b8006003c008833704261414080840b0726147c133815504ae051c09f8137025e0924292820f07560e3428584cb011a02d4054451d8006003c003801300220cdc1e980170426079428281010a2e044c08b811b0a0e0904123812d026a04f40a2825502a61474132821908160e4c28c822b0a3e099c0aa8257028e04fc09b812f0492090c08e823d041e0d941c684cb0962033c06a80b88a3f000400480150006003c0038013000a004415f82d7058a0ce416383d1082e00640f385050202141c0cd8193031205fc0ba816904e205cc10e817d081a061c0c881990516067c11281a7089211bc2418447035e145414f81cb03760ab415581bd03920ac415081cf036206a414c82930452089c1f2841507ce13cc05880b5012a026c27184ed05ba10ec245823103ae0c8c15d82348a33002400a8003001e004c00882d7066e0ce420b82130a2e044c2838455089e08941458191030e05f40b9816904de099c10e8155081a095c27a814701ba)) (q (ReplayFast.packedGroup 4 0x834105851f0a4a057c1248157025e096409b8149027e05040a3813904ae04c40aa824b04ce086c1cb839d041208440838245046e047c087823f022a08ea287c00100160054001800f00220ce41a280210a0a03fc080850f03e21434285844307020e1c1c18523016a022c112850704360e641cd84b68a0f0054001800f000e004c008833707a6084c28281010a2e044c286822b0a16110c1c18217041e08f408e8121048e04b409a813d028a09540a9850704ca063c0b3818502f605c2286c0010016002400a8003001e001c009832f06720f441ea8213006a145c0898117023614340d9850f08e21214227842107ea0fcc1fb8225045e086c108822904820a6c123812d026a04f40a2850902a609940b3817102f606140c78289033e0a4c14c822703620c6c18481b7046a08cc0dd82bd05560adc0e4450b8002002c001800f000e004c195832d065e0cdc19c83d107a60f54109822b0a16086c1f6841d072e0e641cd839d045208bc104820b041a084428e8107033208dc0c8810f030e08ec0be811502e604640b4811d02be055c2938149028204e4098824b048a144408f8155047e05741078167079205c4112817b0512063c0c2450b8002002c00480150006003c003801300220cac196833706720f5410985050a2e044c287850b041e) (q (ReplayFast.packedGroup 1 0xc007800700260014008832b065a0cbc19b83d307aa084c28281010a2e044c286822b0a16110c1bf8383042e083c11e811d0a1e11641e383c5045e) (ReplayFast.packedGroup 0 0x40058009002a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_8 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_8).2 = 0x10002000100002000000001000240000200010080000000040400810181420260 := by rfl
theorem last_8 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10002000100002000000001000240000200010080000000040400810181420260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_8 ok_8
set_option maxRecDepth 65536 in
private def pr_9 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x72c159810703a208dc0ea810f03ae077c11d848b022a07ec08c811d048609240978137027e051c12b815504be057428c826f03e20b4424b821d06e20c0411884370856134c25980d901d2037a290c0010012000c00780070026001400882bf05ae0b1419c82cb058e0f4c1ea8417002e0064010821303ca079c28280ff02020994133816704de055412e8171043a095c0bd8275081a051c0c2827b027e063c09b8289025e0a4c12482270486047408c81150476043c11b8107041214640f882d106360c24252803f0096010402180450916125c17b82df05f20b741b18507043e08841d683cf077a0edc26884df015602d404a45198022005c0f28505020208642058393071a12c426580b901aa033a287c0010016001c00983d307aa084c1fa841d072e08ac1178209055a041c0de82370542043c0d8823b0a1e04540aa811904ae04740a38243027e092409b812e8a23000400480150006003c0038013000a0afc16b82c5066e0b1c1e883d307aa006410981e7041e08f408e8243049204bc09b813f028e05340a98511089211bc2418459089e0f2c223822f0456085c12b815502ba059c0b8817b030a063c0cb819d0a2e072c15681bd054206c40d481a10336064c0c4817f02ea05ac285851f04360fb41148297053206bc0cf829f033206ec0c882ab030e07240be81cf056e05cc119826f087a087411a840d057614640eb848a8a3f001c009801105ae0f4420b8505020209a4133825f02d209c40b9821d02fa10340c381910332067c14981a70532089c0d78229053e0f941f3841503760aac0e482b1056e08cc1848311043208c4205843b09e613b405880b50135142e00080070026001400882bf05ae0b1416383d1082e0064013803503ce075415e81d7046a122c0fd8519043609a4133825f02d209c40b9821d02fa061c0c88199033e0a4c14c822704520b7418d83e7082a138c10c8095081602d405884f28a33002c003801300220f4420b850507be0fb41148299033e0a440cc822703220b7c16e81870206138c13a81f7012a087c07c80b50812106405884f48a2f002400a803503c6074415c82bd046610f411a45118002002c00480150006003c0038013065a0ce41e883d307aa084c01a81e303a60734112851107da0fd420e8397073608a4115822f041208341578107037e08dc151810f036608ec14d8115034208fc145811f032209140c3824b02fa04c40b9813902d205040af814902ae053c12c8155042e143c236848103620a840de82ad0396074415c82bd046610f411a45118002001c0098005057e0b1416383d30032009c0f3821b04ca059c0b8817b030a063c144819f034e06bc288817302fa061c28b819103f60a2c24581a103ae06a428d81d5036208ac0e881cb0a291446000800b00120054001800f000e004c19683d307aa084c01a81e303a607340b4826702aa09740a782570292085c0a08443088a11b42408457089a0de409c822f0456083409882af053e092c0df81bb055607242888519046610f41848235044e0af414981d10352072c28581b08a3300d40f182b705720af40e58235055a0c6c0de822705420a4c0d881a88a23004410c840b0a21145e000800b00120054001800f000e004c0028011057e0b141a282c707a60f5400c803503ce078c0e981cd0a0a061c0c8828b034206a40d8851b045614540e582b303a20ae40ea82bd03ae0784245851d046611cc236822f055e06fc15181b303560a5411382dd020607dc07c84090a2e12dc19e835f0a3114760048015000e004c00883d107aa105c00b803503ca078c0e981cd0a0a040421e8319062a08d4243822f055e06fc15181b303560a6c0d1829504520a3411383e503260bdc188827d0a0e08c41108429087610e41da83e9085a13b4259809b016a028a28dc009002a001c00983d107aa00d40f18471090a10841fb822f04520a6c0d981b9037a0ab40e581d105720af4119843d046914660048015000e004c00883d107aa105c01a81e303a607342828101091211cc2308235045e0abc0df82a3036606ac14d82950452089c1f28467064608c42148439098e13cc04780b50161145e0048015000e004c00883d307aa0fbc20b803503c6074c0e68069018e022406a8085018213cc27a847908aa08ac28a81cb0566074415c82bd046a10f41198473045e13ac1578439037e08c415183230366089c0d582948a2b07140df850a8a2700040058003001e0cbc19b833904260d041bb83c506920e64198820f042e0894108821b04120a2c08381910216061c086817d0a1a05cc0898169047a099c08e81550486095c1248147025e04fc09b450d8002002c195832d04721434106833504151446000800b000e004c008832f05ae0fbc20b82130a0a04041088243048a092408f812f047e04dc08a813f0476051c087814d046e054c12e8107043208241c98397099a086c04180e504ca0224074826f00e6037410e84eb081a1054279450f800e004c1e8815d04ce059c10d817107da05ec11481850532063c0cf82888a1b0004005832d022208e4087820d046e0ccc08382088a17001c00983d107aa0a8c15081b3037a0a6c1568229083e08ba284c00700260f441e983d507d60fcc20d8229045608bc14b82ab035e06ec14f450780020b0416a802903fa127a282c0fd01f5) (q (ReplayFast.packedGroup 5 0x148e00882d7082e00d40f181d30a0a040414582890322067c14981870532089c0be81b102e60a840b4826f037a099c10e82ad04ba10340e582b303a2145c15e823506360c8c10c823108160e4c21b842b08d213cc27d80d101aa0312283c003001e0cdc109814d04aa051c10b813f06f604dc107812f047e0924091811e8a43002400a803503c612242908233033e0ae414c81cb03620ab40de82a08a3f000400480150006003c0028011057e0b1419c82c7082e006401381e70a0a040421e846b06320c5428f8225051606440c3817d02e605a4133850703a2145c0ea84810a42075c10b82930916095411381fb05ba09741848103043207dc2058393072a03e423c847509ea133406e80e901c9141e0008005057e0b5c16282c7002e006401381e503ce141408081cb05620ab40de82a103620a640cf82910a420a241138235031e0c4415d818504f208c40eb81e102f610a4245817103f60bdc1368507043a088421b842b076a0edc25984d701be03a406c451f80120054001800f066e084c01a848307920f2c28b8235041e085c0e582bd047e0ab408f81bd02460a8412481b1025e04dc09f814704ae147c0aa450f8006003c19c8197050e063c1128185079605ec10b817104aa059c13281528a43002400a8003001e0ce42418481044a085c1448255031e054c0c2826502f605c40b345118002002c00480150006003c0038013000a0044196832f057e0b5c162833905960b1c1e883d307aa105c00b80190042084c01a81e503ce078c0e981cd0a0a03fc08082110482091c0968135027a051428883ab07060d941a1837b0792083410b822504aa054c29081a90a3606c4115851503960acc0e882b903aa0af40eb81df03c2122c287843d05e608d4243822f055e06fc15181b3053608a41f683e504360994291817d02e605a41378267043a09741f384150a3207c424b830f06e208c421d842b09da12cc04d80b50145148e0c3851d05160642287c009002a000c00780070026004416b833707a20f5420b803503c6074c0e68505020208cc244847308c608d411782af037e0a8c0d981ab0536068c114828d07da0f9423381930436140c0c48265013e034c07a817f016a035407b81750146030c07684b9071a143c10c825d04ce09c410e83e7082a13b2287c003000a0b5c16582c7002e079428280ff02020b4424b831b06420dc4113823109660a54215828b043a0644137818702fa05ca290c0010016000c0098005057e0b5c16282cb058e005c00c8021004e084c01a81e503ce078c0e9850501fe04040d0828b0322061c0be817302d2057c290821b07be0f841cb850f0412) (ReplayFast.packedGroup 3 0x8c4081843903ee03e420484c309e6023405a80b08a2300040058009002a000c007800700260cac196833706720f441e983d5042600d40f181d3039a082c084810d0a1a044c08b811b0a220fac1f9841b073a0d1c1a58229045608bc10d8209041a0abc08381bf046e0a8c08781b304760a6c08a81a10232066c08e819302420624123817f025a05d409a816b027a05140a5815104c605940b7817903060634287819d0a1207240e7851f0a42141c0a9826502ce05c40bd8185031e148c112844908de0f241e584470466145c1078217056e072c11f82ad023e06f409182a1049206c40978137027e051c12b850b02a9))) (q (ReplayFast.packedGroup 2 0xd241cc83310a26083c10b82250422086c10481a1020e06a428d810b036208ac08685150a1a072c159811303a20ae411e81d5057a04740eb81e10486122c12481fb025e04dc09f814704ae0554133816902e605f428e8233091211cc2308235045e0abc0df82a3036606ac14d82950452089c1f2832305ba) (q (ReplayFast.packedGroup 1 0xc007800700260014008832f057e0b1419b8339058e0f441e983d5082e00640138213006a079c0f181d3039a1414080851106760d3c1a08377078a) (ReplayFast.packedGroup 0 0x40058009002a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_9 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_9).2 = 0x10002000100002000000001000240000200010080000000040400810181820260 := by rfl
theorem last_9 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10002000100002000000001000240000200010080000000040400810181820260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_9 ok_9
set_option maxRecDepth 65536 in
private def pr_10 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x120c24081d703b2089410b848b091a095c17d8155044e05741498167051205c40c7818502f51496000800b0006003c195832d066e0ce419f820d042614640868239022609a42878157041614941cb8209020e08dc087823b022a046408e8243049204bc09b813f028e142c288820f02d208fc0b9811f02fa09140c3824b032204c41458139044a05041e5814904b2085a294c00100160e741a485250435145e000800b001e0cac196832f067e083428c810d0472044c08b811b0482145c1088349041514860008009002a000c00780070026001415f82c5068a0b1c1e983d5003200d40f381e303a60734286822b0342148c0e581d10a36075424381d703b208bc245848d055e0bec0df822705460a540d981aa8a47001c00983d30a1a08ac0e28523037e0a8c0d945258002002c00480150006003c003801306560cb4197833706720f4c1ea833f041a084c01a81e303a6073428c810d0472044c08b811b0a1a08ac1058517048e04b409a813d028a149410b848108ae0f2c1bd851b045e089410781cb055e08f40df811d054606cc29181a1051606440c3817d02e605a41338155029e05240a081390262092c289811f047e045411d810f046e041c10483b9068e08441218249025e04dc09f8147029a054c132816702e205ec0c2818f0a420a22289c0010016001c009832f07a6084c286822b024609141248211025e142409b819f027e0a240a3818f029a06140a9817b04ca05c40b345258002002c00480150006003c0038013065a0cbc19b833907a60f5419f820d042600d40f181d3039a1464086823902261434115825502a609940b3817102f606140c78525044a120c22c83c90a3608bc10781cb055e08f415681bf023a06f415182a1036606c40d585230346144c0c9818902fe05d40b5826902ae09640a48141027204c412585270412041c11b810f0476045411f811f024609141248211025e142409b819f027e06640a3819104ae061c0aa817d04ce05cc0b445278002002c003801300220cbc16b83d1082e005c10981e507420d1c1088243049204bc09b813f028e095c0aa825f04ce05a41388173043a05f42068187032206640cf82930532089c1148309082a0f9c10c84d3081602fc27980d501a11496000800b00120054001800f000e004c002832d065e0afc1628345058e0f441e983d5067e00641068213006a079c0f181d3039a141407f81010a1a08ac144819f0a4a072c0e8851b03aa121c0eb81d903ba08bc245848d055e0bec0df822705460a4c0d9829b035608a414a83eb051608440c88281030e05f40b9816904ce055412b8147027e04dc09782490486047408c81150476043c11b810704120ee411182ef092a0d8424945258002002c001800f000e004c008832d065e0cdc1e9833f001a083410985050202143411581c50a1206fc10882a3036606ac0d1828d032606240bf817502d609a40ab82590292050409c81310496091408f852303420a4c290828b044e0ee40c88309041212ac0c3810700ca05f411b808902e6043c04181690476099c08a825d047e0864107840b07260e541c684ca8a47001c00983d107a60f54286822b03520a6c0d882290542107c0de82ad045d1486001800f058a0d1428280ff02020684149828b044e0a0411182ef05c6123402d805d00b212541b084928a3f00040048003001e001c0098005057e0b1419c8345058e0f4c1ea80190042079c28280ff094a00fc028804b00ae0104021804900a6122c24682fb094e07c416882cf092d1476004850501fe0404194850700b6017402c849506c2124a286c0010016002400a8003001e001c009832b065a0cbc1628339068a0f441ea833f041a084c01a81e303a6073428c810d0472044c08b811b08e21214227844d08420fd41f983f7044a085c117821b042208a41578241037e091c0968135027a051412a815304ca059c0b8817b030a063c144819f053206c40db81bb055607240e7851b039614340d9829b03420a4c145850f044e0644140820b030e05f40b9816904ce055412b8147049e04fc09b812f0492090c08e8119022a08ec0878237020e08241b583b9042a088c16682e3091a07640ea82bb056e08d421e82328a37002400a803503c6074415c82bd046610f411a45198002002c195810b0212041c10583310411145e000800b001e0cb4197833f041a0484120811d042204641a38115041208ec083810f046d1456000800b000e004c19783d107aa084c1f6841d073a08a41178211055a09040de8247054204b40d88135053204f40cf8145051209540c78153030a056c0bd817104d9144e00480150006003c003801306720f4c1468513044a113c115451380120054001800f000e004c19c83d503360a340d08225035211640d8822f05420ab40de45118006003c19b821304ce142c0aa820f029e08fc0a4811f0282091409c81310495143e001800f066e0ce4109834106ee0f141078217044a08f4145811d0322090c0c3824902fa04bc0b9813702d204fc133814702aa095a286c00700260f4c1ea81b9054606f411582ad084208ba285c003001e0ce41bd83c9042e089412b828b02aa0644133818702d205f40b94509800e004c1e883d507d6106c114822f05320ab40d881bd0541141e0048003001e0b141a282f5064e1232282c0fd01f5) (ReplayFast.packedGroup 6 0x89424181d5057a076428382348a4700040058009002a000c007800700260cac196832f066e0f4c1ea833f041a084c286822b0a52072c29181a1051606440c3817d02e605a4282851d042e115c1bb837b045e082c10782ad037a0a840d885090436099c28881550422053c1a38149041205040838139046e04c4087824b0476144c08a811f047d1426000800b001e001c009832d065e0f4419f820d04260fb41cb839d045208241088299020e067c11b8289021e063c11d8185022a05ec11f8171023e059c122815d04960554098814f027205240a0451d8002002c007800700260cac196832f07a20f4c1ea833f041a084c286822b0a2e091c0968135027a051429481cb04aa054c28e821b07da10741cb8399073a08a41178209041608441568107037a08dc150810f036208ec14c8115033e0464144811d031e090c0c2824902f604bc0b8813702ce04fc0ae814702aa095a28ec0010016001c009832f07a6143411585290396148c0d0851d04ca08440b3850902e2067c0bd8289031e0612282c0010016002400a80070026004419783d307aa084c28281010a1a08ac28b8247025a04d409e81450a52072c29181a108e611b4230822f042e0ab412a81bd02a60a840d8851504361474132821102ce14240b8819f02f60a240c781848a2b00040058003001e001c009801106560cb416b833707a60cfc20b8017041a079428281010a32043411c8113022e046c286822b0a52072c1ef83e107c60e6428a820b043a147c206820f07560d9423184e5012a036c05a80e90156038426883bb097114a60048015006a078c29381d10572075415e823303b2122428382348a4f00040058009002a000c007800700260014195832d065e0afc1628339058e0f441e983d5067e00641068213006a079c0f181d3039a141407f82c90a1a08ac235831705e6149c112852904221484288821b07be0f841f6841d072e0e64114822f0412082c1578107037e08dc151810f036608ec14d8115023204741218249025e04dc09f8147029a054c0ad816502de05e40c1818d0a56074428d850b03aa12040eb81db042e122c247825706aa055407c815d03ee059c081817105ba05ec113818505260a240c7452b800e004c1e9850d0456072c15681bd054206c414c819f0a551446288851d042d14860008009002a001c0098005057e0b1416383d307aa006401a81e703c6074c0e6850501fe0b24286822b0342148429181cb03a2146c0ea848703ae076c117848b091e0abc1aa81bf01f20a8c0fb81b3020606ac16e8295044d1476000800b001e0cac196833f041a084c28c810d0472044c28b8247025a04d409e851d0516143c0c8820b030e05f40b9816904ce055412b8147049e04fc10a813706d604bc1048249020e090c11b811d021e046408a823a8a2300040058009002a000c007832b065a0cdc19f820d04261464086823902261474240837706f6146c105820f039608f4291811d0342090c1458249032204bc0c3813702fa04fc0b9814702d2099c2888155022a053c11d8251021e085411b836b020e0822294c0010016002400a8003001e001c009832b065a0cdc1e883d307aa0cfc1068213006a078c0e981cd0a1a08ac1ec83dd07d6106c1ce8347069208a4117821b0412082c1578107037e08dc151810f036608ec14d811503420a2c0c8818702fa05cc0b4826702aa053c0a48141027204c41258529042e12041bd851b041e072c11f8513023d14a6003801305ae0f4c109803503c6074c28281010a1a08ac28b8247025a04d409e81450a3a095412b815304ba093c132821502ce09bc1ba8171043a05ec0c2818f0512067c1498509044e072c15983090622146c1188219086e10ac23e8477099213f40378089010d149e000800b00120054001800f000e004c195832d065e0cdc1e983d5067e08341098519021a08e4089850d0456120c22c83c507920f2c28d822f0416083c10b81cb047a0ab4291811d037a0684150819b0362064c0c4817f02ea05ac28f821b04d2149c0ab820904b2041c0a482370282043c09c823b02620454125823f023e048c1228249042204bc2848137033e04fc0cc81470322095c0c3815502fa099c0b981688a3f0004005800f000e004c196832f07a20cfc106821307da0e5c1ce82290412084414c8107033e08dc0cc810f032208ec0c3811502fa08fc0b9811f02d209140af824b02ae04c412c81390292050228ec0010016002400a8003001e001c009832b065a0cbc19b833907a20f4c1ea833f003e0834109803503c6074c0e6850d045607bc16682e50a3a147c23585210336064c0c4817f02ea05ac29482110a4a086c1ef83e107da10741cb8399045208bc104820b055e041c0df82370546043c0d9823b0536045408c811d048609240978137027e051c0a6815302b605940b781790306063428581cb055a06f415081b10532067c0cc8191030e05f40b9816902be055c295822507920f2c1078217047e096408f8149048a05041258139026114ae003801300220b5c1e98417002e0794286822b050e0a240ce8291031e0a5c1138185035e0c24188817b053e05c40dd816704da0aac0ae821d056209742068231043210dc20584d309e602fc06a80d08a17000400480150006003c00282bf058a0ce41a282c70032079c0e8851b03aa)) (q (ReplayFast.packedGroup 2 0x11bc22c83c507920f2c119822f0416083c10b82ad047a09540de811d02a60a840d8851f043609940b3817102f606140c78197033a141c15b81c9055606ec14f81af034e0a5c0cf822903320fac0c88211030e090c0be824902e604bc0b4813704ce04fc0aa8257028d141e00480150006003c19c80350a46) (q (ReplayFast.packedGroup 1 0xc007800700260cac196832f066e0ce41e883d307aa0cfc10682130a32043411c81130a1a08ac28b8247025a04d409e81450a4e14a40e58523044a) (ReplayFast.packedGroup 0 0x40058009002a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_10 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_10).2 = 0x10002000100002000000001000280000200010080000000040400810180420260 := by rfl
theorem last_10 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10002000100002000000001000280000200010080000000040400810180420260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_10 ok_10
set_option maxRecDepth 65536 in
private def pr_11 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x1b03d1)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_11 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_11).2 = 0x80000000000000000000000000000000800000 := by rfl
theorem last_11 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000000000000000000000000000000800000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_11 ok_11
set_option maxRecDepth 65536 in
private def pr_12 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x585)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_12 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_12).2 = 0x20000020220 := by rfl
theorem last_12 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20000020220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_12 ok_12
set_option maxRecDepth 65536 in
private def pr_13 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0xf841f1823b022a08fc08f8513044a112c24184ef03f2139a28dc00b0006003c00980110672101c20b801703ca1414080837306d20eac1c1836506f60f2410b82250a22147428d83d907b612f426180a7016a023228ec0150026004420384170a0a04041b4845508a213d426180b1016a023228dc015000e004c00883ef0a0a04041b983690a36147406a80c109d6117422d84c68a3b00140088407082e141408083690196033426183530981146e0028011080e105c282810106d2020405e808901aa01ac06684c306a61302288c0010016001c009832f07a60f5401a81e303a607341fa841d072e0e74115822f041208441578107037e08dc151810f036608ec14d81150a220464144811d031e090c0c2812702f604b40b8813504da04f40ad814502a6095228cc0010016002400a8003001e001c009832f066e0f4c1ea803503c6074c0e6820f047a04742838209020e08dc087823b022a08fc08f8123024e04b409a813d028a052c0a885170a2a116422783cb045e08ac10b82af04aa06fc0a982a303660a6c28881990322061c0be817304de057413281550436095c1ce8147042204fc1228137025e04a2288c001000a0afc16282c70032079c0cf82930532089c0d882dd0542122c0de81d7055a07540e881ca8a2b002400a8003001e001c009834507a612dc28a844d0455145e000800b065e056c1318153043605341ce8147042204fc1228137025e04a2285c011080e105c00b81e50a0a04041b9836909e612fc06880d50175145616b84350822145410e818f04da06140bd81708a2700040058015000e004c0028011065e0afc16b82c5058e0f441e983d5080e105c00b8019001a00d40f281e703c6074c0e6850502020dcc1b48069018e022406a807d010a02dc25f84bd09ea104c20883d908aa08a410e8211095608ac122841d025208bc09782af026e06fc09f82a3028e06cc0a6829b02a6056c136817102f606140c78289033e0a4c14c822703620b74150848b037a075c15681d503a2072a283c0010016002400a8003001e001c0098011065e0b5c19c83d107a60fbc2038417002e00d40f281e30a0a04041b9836906620d1c1cb82110436090c093812d026a04f40a2814b02a2098c28384bf097a10d42098411069a0e8c114821d04da05c40bd8185031e144c03480c70112035404280c109ea142c22a8225045613ac239848708ae085c12a815304ca09bc0b9817d030e064414581a1053606cc15181bf038a072c0e882b9057a08cc21e82348a27002400a8003001e001c0098011068a0f4c20384170a2613d4042808900e6142c25b8515089a08aa285c009002a001c00983ef08b2113c275451380120054007800700260f4c1f78025005e080c22a822b0a2a112c2418459088e13ac04c80b5015a02bc27781f909cd145600480150006003c003801306720d141ea803503c6074c0e68225096e0a242368457033e08bc14c82af036206fc15082a3037a06cc156829b03960acc14982b90462089c18882328a0f002400a8003001e001c0098011068a0fbc203841700fa02ec04480d500d201cc06884f309ea104c22a84eb08b2115c25b450f8002002c00480150006003c003801300220d141f78407082e005c0f2850502020dcc1b4810303ee03e4287850707560cec28a835706660d1c1cb84bd00fa02ec04480d500d201cc06884f309ea104c22a84eb08b2115c25b451580020054001800f0026004416a8345080e105c00b8019004600340f281e70a0a04041b983690a2a12f403e80a70176035c04480b501aa03a4034807100e6024404a80970192033c06880df09e613d4209841108aa100c20c85130976142c28b8511076a146428d84cf09c6111c0f984d88a37002c0098011082e0f7c1f184e28a33002400a8003001e0d140168201089213a423684b68a2f002c00a8003001e001c0098011068a0fbc20b844108b60f7425b84eb0892111c1ef84e28a2b002c00480150006003c0098011068a101c20b8017003200b400681e503ce1414080837306d20e241ff83d909ea021405880d101ba022405a80d501d20194034808f012a025c05c80e301ca144c25d850b09560f7c1f184e30402112425b846d088213a41da84c7084e12d2289c011080e0084282810106e607c4266450f802a000c007800500220d142038417002e006400d81e503ce141407f810106e6110c1be8395070a0e041c1850f0a220dbc1ff84f5010a034406e808901aa03a403380b901c612ec28584b1096a0efc0f484ae8a230054001800f000e004c008834507de101c20b80170032006c00f803303ca079c282810106e60da425e807d0176035c04480d501d2019c03780770192034406f84bb09e613d425884b50a1610d423c8403077e07a425781ef0992081c22f84f88a1f000400580150006003c0088345080e105c00b81e50a0a04041b9836906ae0cc419984bd00fa029c04480b500d2025425b8449088e1382286c00100160cac0858109020e082c19882088a17002c007801703ca14140808373067a0cfc25845098002002c19683470696082410681070476043c11b45078022101c20b801703ca1414080837306d2141c25e80a7017602d406a808d01a2130c20084f48a0f004420384170a0a04041b4835907fe130c27a808d016a02c2282c0fd01f5) (q (ReplayFast.packedGroup 6 0x4c19682d706720f4428381b30a2a089428e850f0a16104c20885130452087412a815304ca086c1cd8511041914760008003001e001c0098005057e0b5c1628339058e0f4c00c802703ce1474115852702a2145411281fb081e1034245821d0082017c0eb804b00c6075401d803d00c207440e58525037a0a840d881a903420a2c28b819104da061c29581708a2b00040058009002a000c007800700260014196832f057e0b5c1628337058e0f441e983d50032009c0f3851d045614340898505042211bc2418459078e0f141e483cb045e08341078217047a04741218127025a04d409e814504aa054c0ad851b03f61034245821d03ae09b40b8817b030a063c0cb819d0a2a072415581bb053e06bc0d38297033e08a40cc83ed0322086c0c3826502fa05cc13745158a2a073a28dc00700260b5c1e8850d0226143c28581f5082610440828229043a07b428d45058002002c00480150006003c0038013000a0044195832d057e0b5c162833706720b1c1e883d307aa101c00b8019004e07940f3850502020dcc1b4850703661474115850d0226149c0a883d907b60fac20d839d06920d2c25e8229045e086c105820d00fa029c14d82630a12022405a81a102ca0454034808d02de05e40c1818d0a52083c11f811f0246049c0968135027a0514291822508de120c1e5821704aa054c132816702e205ec0c2818f032e067414b81af053e06ec15581c9039e14540eb848b03f6143c28581f50822041410e81ed0a311456004801503aa0aec15b8235087a08ca291c00100120054001800f000e004c00282bf058a0b1c1e98019004e079c28e822b05160a1c0c8819d030e0a5c0be81af02e60a7c29181bb04ca0aac0a981c904aa073c10b846d09020f2c28a850b03f6122c0eb81d505760adc11a843d046514a60088407082e1414080836907560e0c26145278002002c001800f00260044195832f066e101c20b801703ca1414080837306d2052c0a2813d026a04b40938123023e149c10883d907b60d2425e820b014e142405a8115011a08fc10783ab0706130a293c50d0226045c08d82410a4e04940a1812b027604ca28bc0010016000c007832b066e098c10d83990416145c10b837b0a52083a286c00100160cac196850d021a08e4290820d066a082a295c0010016000c00780070026004419582c506720f441e983d5080e105c00b802303ca1414080837306d21474115817b04ea061410f818f05d20a240cf8293034e0a6411381af04520b8414f8413083e12740dd84bf045e07cc24c82ab014e0ec41d382b1016a128404d830309da10ec11845178002002c0038013065a0cbc1e883ed072e0e6c1ce8229041208341088299020e067c11b8289021e063c11d8185022a05ec08c8171023a09b4121815b024e054c0968255026a051409e45298002002c00a8003001e0cb419c844306f20f2c21f820d044a0a2c0c881870a5205c413682630a2e086c08f8397047e082408a81070476043c11b45298002002c001800f000e004c008832b058a0ce41e883d3080e105c00b802303ca1414080837306d205ec13a8185043e063c1748289033e0a4c14c822704520b84209849d097e07cc0538499016a0ebc04684c28a4f000c00783370296094c0a28217027a0dec09a820f025a08f40938243023914960048015000e004c1ea81c3055a072411781cf056e11cc24382bb046610f411a451d8002002c00480150006003c0038013000a0044195832f057e0b5c162833706720b1c1e88407082e005c00c801d004e00340f281e70a0a04041b983690a0e06cc227844d07ea0fcc1fb8451044a085c10d821104520a6c0d0828b0322061c0be81730a3e082c2908113022e046c1208125025604cc09d814304a60544131852304ca054c12a8145049a04f409a812d024e090c08e823d041e0eac1c183430a3a130c0fd840f081a01fc046848b043a022405a804104da0194053804b02e212ac25e803904ea0db41ab81eb043e085417482cd0921148e16b85070366144c137850b081a0872290c00100160cb4286810d022208e4087820d046e0ccc08382088a3f00040058003001e0cb419b850d021a141c0d9833b06820cd4107820d0472044c11e811d0486049c0968135027a051412a81530a3e0992283c009002a001c00983d307aa00d40f18507037e06e415181bd045611c42428421045e0ab40e581d105720af4119843d0469147e0008003001e001400882bf05ae0b141a282c7080e105c00b80190036009c0f281e70a0a03fc080837306d206ac0d1828d032606240bf81750a2612fc28580a70176035c0fd840f081a02d406a80e90916087404680c901be010413782710986012c0b98267072a0e0401b817d04ee097425d8219030e087c25884b505a60a0c0f483bf091a0b6c1114513800e004c16b83d108261044114821d053609bc0d08173051605f40c881868a0f002400a800700260f5401a81e303a607340e282af039608bc0e882b908e6121c15e8233087a08d228dc0010016002400a8003001e001c009801106560b1419b8339068a0fbc2038417002e0064012802f001a07940f3850502020dcc1b4820b0a36083c28c823d00d2022c063811d011202d406a850700fa021405080ad015e02dc10484bd09ea12b408383d90406115411b84ab021e) (ReplayFast.packedGroup 2 0x2002c001800f065e0ce428282110a2a0894286834f06ee0e6410b851f04351436000800b0006003c195832f066e143408985050422082c28e834306f2083c10b823d0a0e04740a28243027a049c09a812c8a3b0004005832d0a3a146c10645078002002c001800f000e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_13 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_13).2 = 0x10002000100002000000002000200000200010080000000040400810181020260 := by rfl
theorem last_13 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10002000100002000000002000200000200010080000000040400810181020260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_13 ok_13
set_option maxRecDepth 65536 in
private def pr_14 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x585)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_14 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_14).2 = 0x20000020220 := by rfl
theorem last_14 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20000020220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_14 ok_14
set_option maxRecDepth 65536 in
private def pr_15 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x310409)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_15 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_15).2 = 0x2000000000000000000000000000000020000000000000000000000000000 := by rfl
theorem last_15 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_15 ok_15
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
private theorem unit_pin {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have b8 : plus l z d 8 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 7 0) = true ↔ _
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
      exact peel_all [113,241] _ (Reuse27.last_15 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b56,b120]) rfl
    ·
      have b56 : plus l z d 56 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 56 = true ↔ (∃ i,(z i).2.val=55 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 55 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_56) (eq.mp a))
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
          exact peel_all [5,9,17,41] _ (Reuse27.last_14 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl <;> simp [b2,b4,b8,b20]) rfl
        ·
          have b20 : plus l z d 20 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 19 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_20) (eq.mp a))
          exact peel_all [5,6,9,17,24,31,32,40,47,58,66,103,112,129,153,169,205,224,241,256] _ (Reuse27.last_13 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b15,b16,b20,b23,b29,b33,b51,b56,b64,b76,b84,b102,b112,b120,b128]) rfl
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
          exact peel_all [5,9,17,41] _ (Reuse27.last_12 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl <;> simp [b2,b4,b8,b20]) rfl
        ·
          have b20 : plus l z d 20 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 19 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_20) (eq.mp a))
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
              exact peel_all [23,151] _ (Reuse27.last_11 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b11,b75]) rfl
            ·
              have b11 : plus l z d 11 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 11 = true ↔ (∃ i,(z i).2.val=10 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 10 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_11) (eq.mp a))
              exact peel_all [5,6,9,17,22,31,32,40,47,58,66,103,112,129,151,153,168,205,224,241,256] _ (Reuse27.last_10 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b11,b15,b16,b20,b23,b29,b33,b51,b56,b64,b75,b76,b84,b102,b112,b120,b128]) rfl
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
              exact peel_all [5,6,9,17,23,24,31,32,40,47,58,66,103,112,129,150,153,168,205,224,241,256] _ (Reuse27.last_9 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b11,b12,b15,b16,b20,b23,b29,b33,b51,b56,b64,b75,b76,b84,b102,b112,b120,b128]) rfl
            ·
              have b11 : plus l z d 11 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 11 = true ↔ (∃ i,(z i).2.val=10 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 10 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_11) (eq.mp a))
              exact peel_all [5,6,9,17,22,24,31,32,40,47,58,66,103,112,129,150,153,168,205,224,241,256] _ (Reuse27.last_8 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b11,b12,b15,b16,b20,b23,b29,b33,b51,b56,b64,b75,b76,b84,b102,b112,b120,b128]) rfl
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
      by_cases h_70 : (∃ i,(z i).2.val=5 ∧ (z i).1≠(z 0).1)
      ·
        have b70 : plus l z d 70 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 70 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 5 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_70)
        by_cases h_6 : (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1)
        ·
          have b6 : plus l z d 6 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 5 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_6)
          exact peel_all [5,9,13] _ (Reuse27.last_7 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl <;> simp [b2,b4,b6]) rfl
        ·
          have b6 : plus l z d 6 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 5 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_6) (eq.mp a))
          exact peel_all [5,6,9,12,17,31,32,47,58,66,103,113,129,141,153,205,224,256] _ (Reuse27.last_6 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b6,b8,b15,b16,b23,b29,b33,b51,b56,b64,b70,b76,b102,b112,b128]) rfl
      ·
        have b70 : plus l z d 70 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 70 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 5 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_70) (eq.mp a))
        by_cases h_6 : (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1)
        ·
          have b6 : plus l z d 6 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 5 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_6)
          exact peel_all [5,9,13] _ (Reuse27.last_5 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl <;> simp [b2,b4,b6]) rfl
        ·
          have b6 : plus l z d 6 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 5 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_6) (eq.mp a))
          exact peel_all [5,6,9,12,17,24,31,32,47,58,66,103,113,129,140,153,205,224,256] _ (Reuse27.last_4 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b6,b8,b12,b15,b16,b23,b29,b33,b51,b56,b64,b70,b76,b102,b112,b128]) rfl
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
          exact peel_all [3,5,6,9,17,24,31,32,47,58,66,103,112,129,131,153,205,224,240,256] _ (Reuse27.last_3 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b8,b12,b15,b16,b23,b29,b33,b51,b56,b64,b65,b76,b102,b112,b120,b128]) rfl
        ·
          have b1 : plus l z d 1 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 1 = true ↔ (∃ i,(z i).2.val=0 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 0 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_1) (eq.mp a))
          exact peel_all [2] _ (Reuse27.last_2 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl <;> simp [b1]) rfl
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
          exact peel_all [130] _ (Reuse27.last_1 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl <;> simp [b65]) rfl
        ·
          have b1 : plus l z d 1 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 1 = true ↔ (∃ i,(z i).2.val=0 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 0 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_1) (eq.mp a))
          exact peel_all [2] _ (Reuse27.last_0 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl <;> simp [b1]) rfl
