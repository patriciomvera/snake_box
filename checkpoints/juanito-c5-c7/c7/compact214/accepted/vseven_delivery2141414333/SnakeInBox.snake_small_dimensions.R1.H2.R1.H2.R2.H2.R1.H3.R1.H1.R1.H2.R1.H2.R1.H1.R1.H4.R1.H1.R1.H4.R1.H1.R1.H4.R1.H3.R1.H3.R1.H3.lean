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
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 124802288115811)) (leaf 58384687)) (.fork (.fork (leaf 4555249) (leaf 1129071441200555326253214793800)) (leaf 34636831121435))) (.fork (.fork (.fork (leaf 4424093) (leaf 138004750229731)) (leaf 451026428647)) (.fork (leaf 55581291) (leaf 95111044505643)))) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 132506789388489)) (leaf 50467438656)) (.fork (leaf 54335955) (leaf 70926889525345))) (.fork (.fork (.fork (leaf 4473257) (leaf 767577834835439091427274178582)) (leaf 464852542219)) (.fork (leaf 56711925) (leaf 103916265447477))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,(endC h 22 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 13 26 5 (by decide +kernel))⟩,⟨(monoC true 16 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 22 44 9 (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 633) (leaf 129207986053219)) (leaf 43219853397)) (.fork (.fork (leaf 53401953) (leaf 1247920940039705221737177612408)) (leaf 62129454243913))) (.fork (.fork (.fork (leaf 4440525) (leaf 140204577906811)) (leaf 455858856691)) (.fork (leaf 56138415) (leaf 99517413531813)))) (.fork (.fork (.fork (.fork (leaf 4325687) (leaf 136905372803241)) (leaf 435857973953)) (.fork (leaf 54909465) (leaf 80823433846787))) (.fork (.fork (.fork (leaf 4506027) (leaf 1010224360840251973481186525208)) (leaf 473711993635)) (.fork (leaf 57449295) (leaf 114912724066449))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 41 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 4 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 16 32 8 (by decide +kernel))⟩,⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(monoC true 12 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(incC true 28 56 9 (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 125908377247941)) (leaf 40266702889)) (.fork (.fork (leaf 5218380) (leaf 1183547452611514839356069363806)) (leaf 56628540203047))) (.fork (.fork (.fork (leaf 4432411) (leaf 139104664461493)) (leaf 453979579121)) (.fork (leaf 55810695) (leaf 96218744414255)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 134702591025205)) (leaf 52883652708)) (.fork (leaf 54680061) (leaf 70927023743073))) (.fork (.fork (.fork (leaf 4489629) (leaf 955748349207967563039883952259)) (leaf 467805692693)) (.fork (leaf 57072417) (leaf 107212249784323))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 15 31 5 (by decide +kernel))⟩,⟨(monoC true 17 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 681) (leaf 132503030833321)) (leaf 46843117578)) (.fork (leaf 53942691) (leaf 70925010214945))) (.fork (.fork (.fork (leaf 4456873) (leaf 713101823203226734181090525200)) (leaf 461630923525)) (.fork (leaf 56367819) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 4407727) (leaf 138001528610971)) (leaf 443375084243)) (.fork (leaf 55237185) (leaf 86322065793051))) (.fork (.fork (.fork (leaf 4522489) (leaf 1064700371882249584611865968782)) (leaf 478410187567)) (.fork (leaf 58022805) (leaf 120409073868827))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [40, 64, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(incC true 20 41 7 (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 8 16 3 (by decide +kernel))⟩,⟨(monoC true 14 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,(incC true 31 62 11 (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 124807791796355)) (leaf 58384725)) (.fork (.fork (leaf 5014110) (leaf 1138976170883411369896697168012)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 4424129) (leaf 138005152948451)) (leaf 452503003883)) (.fork (leaf 55646835) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 133605898084451)) (leaf 51809779796)) (.fork (leaf 54516201) (leaf 70926889607261))) (.fork (.fork (.fork (leaf 4473315) (leaf 841863304062557166928214392852)) (leaf 466329117457)) (.fork (leaf 56892171) (leaf 106115288703129))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(endC h 41 true (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 14 28 5 (by decide +kernel))⟩,⟨(monoC true 16 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 41 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 23 47 9 (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 130306960662733)) (leaf 45099130993)) (.fork (leaf 53746059) (leaf 66528440279095))) (.fork (.fork (.fork (leaf 4440573) (leaf 140204578824383)) (leaf 460020114175)) (.fork (leaf 56302275) (leaf 101716972740661)))) (.fork (.fork (.fork (.fork (leaf 4407695) (leaf 136905641205941)) (leaf 437603017411)) (.fork (leaf 55073325) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 4522395) (leaf 1049828770395719859609753681960)) (leaf 475457037097)) (.fork (leaf 57662313) (leaf 119311441666247))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel))⟩,(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel))⟩,(incC true 19 38 6 (by decide +kernel))⟩,⟨(monoC true 20 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(incC true 29 59 11 (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 128107668906181)) (leaf 42414448713)) (.fork (.fork (leaf 53008689) (leaf 1228113899115955198962762645616)) (leaf 61029808201775))) (.fork (.fork (.fork (leaf 4440491) (leaf 139105067163771)) (leaf 455321920243)) (.fork (leaf 55974555) (leaf 97318524526737)))) (.fork (.fork (.fork (.fork (leaf 4309295) (leaf 134705812644067)) (leaf 54225993848)) (.fork (leaf 54843921) (leaf 72019286728707))) (.fork (.fork (.fork (leaf 4489713) (leaf 990414901474535384244131266576)) (leaf 470893077275)) (.fork (leaf 57252663) (leaf 112711552966797))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 16 32 4 (by decide +kernel))⟩,⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,(carry (missingC h 59 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,(incC true 26 52 10 (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 132505178595533)) (leaf 48453926946)) (.fork (leaf 54139323) (leaf 70926084087889))) (.fork (.fork (.fork (leaf 4456953) (leaf 747768376060085867642511212558)) (leaf 464315605771)) (.fork (leaf 56531679) (leaf 103915459813421)))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 138004481663099)) (leaf 444985893593)) (.fork (leaf 55417431) (leaf 89619526868995))) (.fork (.fork (.fork (leaf 4538781) (leaf 1109271653573446052925511303232)) (leaf 18144022454295)) (.fork (leaf 58219437) (leaf 121510062301381))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 9 19 4 (by decide +kernel))⟩,⟨(monoC true 15 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 124805778268291)) (leaf 58384695)) (.fork (.fork (leaf 4563499) (leaf 1138976170440675999679115264076)) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 4424109) (leaf 138005018534011)) (leaf 451294896871)) (.fork (leaf 55614063) (leaf 95118829920301)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 132507057823917)) (leaf 51004375112)) (.fork (leaf 54483429) (leaf 70926889590881))) (.fork (.fork (.fork (leaf 4473289) (leaf 827006209981051255051862458382)) (leaf 466060649233)) (.fork (leaf 56859399) (leaf 106114751766673))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 13 26 7 (by decide +kernel))⟩,⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 35 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(incC true 23 47 7 (by decide +kernel))⟩,⟨(monoC true 23 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 130304007577645)) (leaf 44562194537)) (.fork (.fork (leaf 53582199) (leaf 1257824460501553204927940493436)) (leaf 65427854778423))) (.fork (.fork (.fork (leaf 4440549) (leaf 140204578660475)) (leaf 457201197817)) (.fork (leaf 56171187) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 136905372803301)) (leaf 437334549187)) (.fork (leaf 55040553) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 4506097) (leaf 1015176725534081272640691126410)) (leaf 473980461859)) (.fork (leaf 57629541) (leaf 118207768879239))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (bothC h 51 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 17 35 7 (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,(incC true 4 8 2 (by decide +kernel))⟩,⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 125909316690019)) (leaf 41206341687)) (.fork (.fork (leaf 52822711) (leaf 1198399711211152762293703704676)) (leaf 56631493189671))) (.fork (.fork (.fork (leaf 4440475) (leaf 139105066770555)) (leaf 454248047345)) (.fork (leaf 55941783) (leaf 97318390243373)))) (.fork (.fork (.fork (.fork (leaf 4292897) (leaf 134705544077493)) (leaf 53689057392)) (.fork (leaf 54712833) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 4489645) (leaf 985462537371051437238592258062)) (leaf 470624609051)) (.fork (leaf 57105189) (leaf 109411541508227))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 26 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 1 2 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(monoC true 18 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(incC true 26 52 8 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 132505178579089)) (leaf 47380054034)) (.fork (leaf 53975463) (leaf 70925010313249))) (.fork (.fork (.fork (leaf 4456905) (leaf 742796666782183246296282071052)) (leaf 463107498759)) (.fork (leaf 56498907) (leaf 102814740275227)))) (.fork (.fork (.fork (.fork (leaf 4407759) (leaf 138003542139035)) (leaf 443643552467)) (.fork (leaf 55384659) (leaf 87421576536091))) (.fork (.fork (.fork (leaf 4538755) (leaf 1079557465668652625655670014100)) (leaf 11545476112387)) (.fork (leaf 58186665) (leaf 121509793800269))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 64, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,(incC true 21 42 7 (by decide +kernel))⟩,⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 8 16 5 (by decide +kernel))⟩,⟨(monoC true 15 3 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 125906229502117)) (leaf 38118957065)) (.fork (.fork (leaf 5021748) (leaf 1158785629363652716748094996564)) (leaf 53330676293663))) (.fork (.fork (.fork (leaf 4424165) (leaf 139103053652125)) (leaf 452771472107)) (.fork (leaf 55777923) (leaf 96218610196615)))) (.fork (.fork (.fork (.fork (leaf 4260129) (leaf 133606435217507)) (leaf 52212482138)) (.fork (leaf 54548973) (leaf 70926889607285))) (.fork (.fork (.fork (leaf 4489617) (leaf 911196408632676376074215096368)) (leaf 467537224469)) (.fork (leaf 56924943) (leaf 107211444477955))))) :=
  ⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (bothC h 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 25 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 44 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 24 49 7 (by decide +kernel))⟩,⟨(monoC true 23 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 131403384971311)) (leaf 45636067449)) (.fork (leaf 53778831) (leaf 70922862534689))) (.fork (.fork (.fork (leaf 4456849) (leaf 140204713140347)) (leaf 460288582399)) (.fork (leaf 56335047) (leaf 101716973625397)))) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 138001260044443)) (leaf 440556167885)) (.fork (leaf 55204413) (leaf 85222151577731))) (.fork (.fork (.fork (leaf 4522433) (leaf 1054795642494563965795006758954)) (leaf 476933612333)) (.fork (leaf 57842559) (leaf 120406926319643))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bothC h 59 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩,⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 6 13 4 (by decide +kernel))⟩,⟨(monoC true 14 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,(incC true 30 61 11 (by decide +kernel))⟩,⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 129207851311203)) (leaf 42686259806)) (.fork (.fork (leaf 53205321) (leaf 1228113899115955198964373520496)) (leaf 62127843418185))) (.fork (.fork (.fork (leaf 4440499) (leaf 140200686117047)) (leaf 455590388467)) (.fork (leaf 56007327) (leaf 99516339658901)))) (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 136903761928345)) (leaf 54628696190)) (.fork (leaf 54876693) (leaf 76425118900227))) (.fork (.fork (.fork (leaf 4506001) (leaf 1005271996146404660473263865878)) (leaf 472235418401)) (.fork (leaf 57285435) (leaf 114912723574861))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(incC true 27 55 9 (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4227361) (leaf 132506789224649)) (leaf 49796268086)) (.fork (leaf 54303183) (leaf 70926621089889))) (.fork (.fork (.fork (leaf 4473219) (leaf 747768376060085868192602603534)) (leaf 464584073995)) (.fork (leaf 56679153) (leaf 103915996749877)))) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 138004481728715)) (leaf 445254361817)) (.fork (leaf 55450203) (leaf 91819355463811))) (.fork (.fork (.fork (leaf 4555181) (leaf 1109271653573455062324326170688)) (leaf 29140078338053)) (.fork (leaf 58384681) (leaf 124801482793059))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩,(incC true 22 44 7 (by decide +kernel))⟩,⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 124805644050563)) (leaf 58384693)) (.fork (.fork (leaf 4555261) (leaf 1129071441495734758279226654792)) (leaf 35737416622125))) (.fork (.fork (.fork (leaf 4424105) (leaf 138005018271867)) (leaf 451160662759)) (.fork (leaf 55597677) (leaf 95115071037483)))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 132507057627309)) (leaf 50601672770)) (.fork (leaf 54352341) (leaf 70926889590849))) (.fork (.fork (.fork (leaf 4473269) (leaf 812149115899509319876720771140)) (leaf 465926415121)) (.fork (leaf 56728311) (leaf 105015105675311))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩,(endC h 25 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 13 26 6 (by decide +kernel))⟩,⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,(incC true 23 47 6 (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 130303738880045)) (leaf 43488321625)) (.fork (.fork (leaf 53565813) (leaf 1252872095844639916863203786938)) (leaf 62129856897071))) (.fork (.fork (.fork (leaf 4440533) (leaf 140204578398331)) (leaf 457066963705)) (.fork (leaf 56154801) (leaf 99517815234611)))) (.fork (.fork (.fork (.fork (leaf 4325719) (leaf 136905372803273)) (leaf 435992208065)) (.fork (leaf 55024167) (leaf 83022725570691))) (.fork (.fork (.fork (leaf 4506029) (leaf 1010224360840251973481320742936)) (leaf 473846227747)) (.fork (leaf 57465681) (leaf 114912858316945))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(monoC true 19 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,(incC true 3 7 3 (by decide +kernel))⟩,⟨(monoC true 13 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 125909316427875)) (leaf 40669405231)) (.fork (.fork (leaf 5218911) (leaf 1193447346517305449837751713954)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 4440451) (leaf 139104933028021)) (leaf 454113813233)) (.fork (leaf 55827081) (leaf 97318390046765)))) (.fork (.fork (.fork (.fork (leaf 4276489) (leaf 134702859460661)) (leaf 53286355050)) (.fork (leaf 54696447) (leaf 70927023808609))) (.fork (.fork (.fork (leaf 4489643) (leaf 985452865374135659451705769998)) (leaf 470490374939)) (.fork (leaf 57088803) (leaf 107213323526147))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(incC true 15 31 6 (by decide +kernel))⟩,⟨(monoC true 17 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel))⟩,(incC true 26 52 7 (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 132504104607917)) (leaf 47245819920)) (.fork (leaf 53959077) (leaf 70925010280481))) (.fork (.fork (.fork (leaf 4456897) (leaf 732911281978543932467369525284)) (leaf 461765157637)) (.fork (leaf 56482521) (leaf 102814740209691)))) (.fork (.fork (.fork (.fork (leaf 4407743) (leaf 138003407790235)) (leaf 443509318355)) (.fork (leaf 55253571) (leaf 86322065858587))) (.fork (.fork (.fork (leaf 4530727) (leaf 1074605100974805312646807699506)) (leaf 7147429601283)) (.fork (leaf 58039191) (leaf 121509793341517))))) :=
  ⟨⟨⟨⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 124808194449539)) (leaf 58399683)) (.fork (.fork (leaf 5014111) (leaf 1143928535577249675705230868622)) (leaf 52229017165851))) (.fork (.fork (.fork (leaf 4424153) (leaf 139100905971885)) (leaf 452637237995)) (.fork (leaf 55761537) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 133606032564323)) (leaf 51944013910)) (.fork (leaf 54532587) (leaf 70926889607277))) (.fork (.fork (.fork (leaf 4473317) (leaf 846815668756404478836625424406)) (leaf 467402990357)) (.fork (leaf 56908557) (leaf 106115557138605))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,(monoC true 31 11 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,(incC true 14 28 6 (by decide +kernel))⟩,⟨(monoC true 17 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 130307497500845)) (leaf 45501833335)) (.fork (leaf 53762445) (leaf 68723570810925))) (.fork (.fork (.fork (leaf 4456847) (leaf 140204578857083)) (leaf 460154348287)) (.fork (leaf 56318661) (leaf 101716973494325)))) (.fork (.fork (.fork (.fork (leaf 4407703) (leaf 137997233135739)) (leaf 440421933773)) (.fork (leaf 55089711) (leaf 85221748859011))) (.fork (.fork (.fork (leaf 4522397) (leaf 1049843277800734667185862017064)) (leaf 476799378221)) (.fork (leaf 57826173) (leaf 120406926254107))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 19 38 7 (by decide +kernel))⟩,⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(incC true 6 13 3 (by decide +kernel))⟩,⟨(monoC true 13 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(monoC true 28 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 601) (leaf 128108474425541)) (leaf 42682916941)) (.fork (.fork (leaf 53188935) (leaf 1228113899115955198964373258352)) (leaf 62125695688749))) (.fork (.fork (.fork (leaf 4440493) (leaf 139105067229307)) (leaf 455456154355)) (.fork (leaf 55990941) (leaf 98416693764227)))) (.fork (.fork (.fork (.fork (leaf 4309327) (leaf 136901614280857)) (leaf 54494462076)) (.fork (leaf 54860307) (leaf 72020360470531))) (.fork (.fork (.fork (leaf 4497955) (leaf 990414902064898750246514917392)) (leaf 472101184289)) (.fork (leaf 57269049) (leaf 113809185431687))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (bothC h 37 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(incC true 27 55 8 (by decide +kernel))⟩,⟨(monoC true 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 132506789159081)) (leaf 48856629288)) (.fork (leaf 54155709) (leaf 70926621089857))) (.fork (.fork (.fork (leaf 4465183) (leaf 747768376060085868192602570766)) (leaf 464449839883)) (.fork (leaf 56548065) (leaf 103915728511021)))) (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 138004481728683)) (leaf 445120127705)) (.fork (leaf 55433817) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 4538829) (leaf 1109271653573455062323789299776)) (leaf 26941189365801)) (.fork (leaf 58383297) (leaf 121510330736797))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 19 (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩,(incC true 22 44 6 (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,(incC true 9 19 5 (by decide +kernel))⟩,⟨(monoC true 15 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 124806046703747)) (leaf 58384719)) (.fork (.fork (leaf 4972718) (leaf 1138976170883397857448144502860)) (leaf 40134925950981))) (.fork (.fork (.fork (leaf 4424117) (leaf 138005018599603)) (leaf 452368769771)) (.fork (leaf 55630449) (leaf 95119231787051)))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 133605897822307)) (leaf 51407077454)) (.fork (leaf 54499815) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 4473305) (leaf 827006209981051255601953816590)) (leaf 466194883345)) (.fork (leaf 56875785) (leaf 106114751783085))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(endC h 38 true (by decide))⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(monoC true 16 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 38 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(incC true 23 47 8 (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 130306155323469)) (leaf 44964896879)) (.fork (.fork (leaf 53598585) (leaf 2832537685053138941085243776625896084418019386)) (leaf 66524279136309))) (.fork (.fork (.fork (leaf 4440571) (leaf 140204578791547)) (leaf 457335431929)) (.fork (leaf 56187573) (leaf 100617059377319)))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 136905641074869)) (leaf 437468783299)) (.fork (leaf 55056939) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 4522393) (leaf 1020129090227928585098253926428)) (leaf 475322802985)) (.fork (leaf 57645927) (leaf 119311441272983))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (bothC h 54 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 4 (by decide)),(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 17 35 8 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,(incC true 4 8 3 (by decide +kernel))⟩,⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 127008827564131)) (leaf 41877512257)) (.fork (.fork (leaf 53002939) (leaf 1228113899115946189564484649072)) (leaf 57731273482279))) (.fork (.fork (.fork (leaf 4440477) (leaf 139105067032699)) (leaf 454382281457)) (.fork (leaf 55958169) (leaf 97318524280879)))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 134705544192197)) (leaf 53823291506)) (.fork (leaf 54729219) (leaf 72018749857795))) (.fork (.fork (.fork (leaf 4489665) (leaf 990405230067978467210733617168)) (leaf 470758843163)) (.fork (leaf 57236277) (leaf 112711552868493))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 2 4 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 15 31 8 (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 71, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 132505178579145)) (leaf 48051224604)) (.fork (leaf 54122937) (leaf 70926084087873))) (.fork (.fork (.fork (leaf 4456945) (leaf 747749031476021552104815771662)) (leaf 463241732871)) (.fork (leaf 56515293) (leaf 102814874558491)))) (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 138004481400955)) (leaf 443777786579)) (.fork (leaf 55401045) (leaf 89619258433539))) (.fork (.fork (.fork (leaf 4538769) (leaf 1104319288916514748262704726078)) (leaf 18144022454287)) (.fork (leaf 58203051) (leaf 121510062301261))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 13 (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(monoC true 21 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 8 16 6 (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 125907840344261)) (leaf 39729766433)) (.fork (.fork (leaf 5021876) (leaf 1168690358751333830316596461656)) (leaf 56628003282983))) (.fork (.fork (.fork (leaf 4424177) (leaf 139104127393965)) (leaf 452905706219)) (.fork (leaf 55794309) (leaf 96218744217647)))) (.fork (.fork (.fork (.fork (leaf 4260143) (leaf 134702322327605)) (leaf 52615184480)) (.fork (leaf 54663675) (leaf 70927023743041))) (.fork (.fork (.fork (leaf 4489627) (leaf 935920755438411884356153589818)) (leaf 467671458581)) (.fork (leaf 57056031) (leaf 107211712913411))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,(carry (bothC h 15 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 25 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,(incC true 14 28 8 (by decide +kernel))⟩,⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 47 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,(incC true 24 49 8 (by decide +kernel))⟩,⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 132503030833297)) (leaf 46574649350)) (.fork (leaf 53926305) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 4456857) (leaf 653673446877058986333161201670)) (leaf 461496689413)) (.fork (leaf 56351433) (leaf 101716973658265)))) (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 138001394393243)) (leaf 440690401997)) (.fork (leaf 55220799) (leaf 85222285795459))) (.fork (.fork (.fork (leaf 4522457) (leaf 1059748007188411278803332268172)) (leaf 478275953455)) (.fork (leaf 58006419) (leaf 120407060602907))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 2 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,(incC true 20 41 6 (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,(incC true 31 62 10 (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 625) (leaf 129207851573347)) (leaf 42951385169)) (.fork (.fork (leaf 53385567) (leaf 1247920940039696207939779362936)) (leaf 62129454243881))) (.fork (.fork (.fork (leaf 4440501) (leaf 140203907735727)) (leaf 455724622579)) (.fork (leaf 56122029) (leaf 99516876496949)))) (.fork (.fork (.fork (.fork (leaf 4325665) (leaf 136903762026649)) (leaf 434381398715)) (.fork (leaf 54893079) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4506025) (leaf 1010214688548219814063071363096)) (leaf 472369652513)) (.fork (leaf 57432909) (leaf 114912724033677))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 4 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩,(incC true 16 32 7 (by decide +kernel))⟩,⟨(monoC true 19 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩,(incC true 2 4 2 (by decide +kernel))⟩,⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩,⟨(monoC true 26 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 132506789388457)) (leaf 50064736314)) (.fork (leaf 54319569) (leaf 70926889525313))) (.fork (.fork (.fork (leaf 4473241) (leaf 762606125262424593148619816980)) (leaf 464718308107)) (.fork (leaf 56695539) (leaf 103915996946589)))) (.fork (.fork (.fork (.fork (leaf 4424089) (leaf 138004616012003)) (leaf 445388595929)) (.fork (leaf 55466589) (leaf 94018647187587))) (.fork (.fork (.fork (leaf 4555235) (leaf 1109271653573455062324326301760)) (leaf 31339772813353)) (.fork (leaf 58384685) (leaf 124801751244899))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 9 19 7 (by decide +kernel))⟩,⟨(monoC true 15 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 124802288115811)) (leaf 58384687)) (.fork (.fork (leaf 4555249) (leaf 1129071441200555326253214793800)) (leaf 34636831121435))) (.fork (.fork (.fork (leaf 4424093) (leaf 138004750229731)) (leaf 451026428647)) (.fork (leaf 55581291) (leaf 95111044505643)))) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 132506789388489)) (leaf 50467438656)) (.fork (leaf 54335955) (leaf 70926889525345))) (.fork (.fork (.fork (leaf 4473257) (leaf 767577834835439091427274178582)) (leaf 464852542219)) (.fork (leaf 56711925) (leaf 103916265447477))))) (.fork (.fork (.fork (.fork (.fork (leaf 633) (leaf 129207986053219)) (leaf 43219853397)) (.fork (.fork (leaf 53401953) (leaf 1247920940039705221737177612408)) (leaf 62129454243913))) (.fork (.fork (.fork (leaf 4440525) (leaf 140204577906811)) (leaf 455858856691)) (.fork (leaf 56138415) (leaf 99517413531813)))) (.fork (.fork (.fork (.fork (leaf 4325687) (leaf 136905372803241)) (leaf 435857973953)) (.fork (leaf 54909465) (leaf 80823433846787))) (.fork (.fork (.fork (leaf 4506027) (leaf 1010224360840251973481186525208)) (leaf 473711993635)) (.fork (leaf 57449295) (leaf 114912724066449)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 125908377247941)) (leaf 40266702889)) (.fork (.fork (leaf 5218380) (leaf 1183547452611514839356069363806)) (leaf 56628540203047))) (.fork (.fork (.fork (leaf 4432411) (leaf 139104664461493)) (leaf 453979579121)) (.fork (leaf 55810695) (leaf 96218744414255)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 134702591025205)) (leaf 52883652708)) (.fork (leaf 54680061) (leaf 70927023743073))) (.fork (.fork (.fork (leaf 4489629) (leaf 955748349207967563039883952259)) (leaf 467805692693)) (.fork (leaf 57072417) (leaf 107212249784323))))) (.fork (.fork (.fork (.fork (.fork (leaf 681) (leaf 132503030833321)) (leaf 46843117578)) (.fork (leaf 53942691) (leaf 70925010214945))) (.fork (.fork (.fork (leaf 4456873) (leaf 713101823203226734181090525200)) (leaf 461630923525)) (.fork (leaf 56367819) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 4407727) (leaf 138001528610971)) (leaf 443375084243)) (.fork (leaf 55237185) (leaf 86322065793051))) (.fork (.fork (.fork (leaf 4522489) (leaf 1064700371882249584611865968782)) (leaf 478410187567)) (.fork (leaf 58022805) (leaf 120409073868827))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 124807791796355)) (leaf 58384725)) (.fork (.fork (leaf 5014110) (leaf 1138976170883411369896697168012)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 4424129) (leaf 138005152948451)) (leaf 452503003883)) (.fork (leaf 55646835) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 133605898084451)) (leaf 51809779796)) (.fork (leaf 54516201) (leaf 70926889607261))) (.fork (.fork (.fork (leaf 4473315) (leaf 841863304062557166928214392852)) (leaf 466329117457)) (.fork (leaf 56892171) (leaf 106115288703129))))) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 130306960662733)) (leaf 45099130993)) (.fork (leaf 53746059) (leaf 66528440279095))) (.fork (.fork (.fork (leaf 4440573) (leaf 140204578824383)) (leaf 460020114175)) (.fork (leaf 56302275) (leaf 101716972740661)))) (.fork (.fork (.fork (.fork (leaf 4407695) (leaf 136905641205941)) (leaf 437603017411)) (.fork (leaf 55073325) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 4522395) (leaf 1049828770395719859609753681960)) (leaf 475457037097)) (.fork (leaf 57662313) (leaf 119311441666247)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 128107668906181)) (leaf 42414448713)) (.fork (.fork (leaf 53008689) (leaf 1228113899115955198962762645616)) (leaf 61029808201775))) (.fork (.fork (.fork (leaf 4440491) (leaf 139105067163771)) (leaf 455321920243)) (.fork (leaf 55974555) (leaf 97318524526737)))) (.fork (.fork (.fork (.fork (leaf 4309295) (leaf 134705812644067)) (leaf 54225993848)) (.fork (leaf 54843921) (leaf 72019286728707))) (.fork (.fork (.fork (leaf 4489713) (leaf 990414901474535384244131266576)) (leaf 470893077275)) (.fork (leaf 57252663) (leaf 112711552966797))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 132505178595533)) (leaf 48453926946)) (.fork (leaf 54139323) (leaf 70926084087889))) (.fork (.fork (.fork (leaf 4456953) (leaf 747768376060085867642511212558)) (leaf 464315605771)) (.fork (leaf 56531679) (leaf 103915459813421)))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 138004481663099)) (leaf 444985893593)) (.fork (leaf 55417431) (leaf 89619526868995))) (.fork (.fork (.fork (leaf 4538781) (leaf 1109271653573446052925511303232)) (leaf 18144022454295)) (.fork (leaf 58219437) (leaf 121510062301381)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 124805778268291)) (leaf 58384695)) (.fork (.fork (leaf 4563499) (leaf 1138976170440675999679115264076)) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 4424109) (leaf 138005018534011)) (leaf 451294896871)) (.fork (leaf 55614063) (leaf 95118829920301)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 132507057823917)) (leaf 51004375112)) (.fork (leaf 54483429) (leaf 70926889590881))) (.fork (.fork (.fork (leaf 4473289) (leaf 827006209981051255051862458382)) (leaf 466060649233)) (.fork (leaf 56859399) (leaf 106114751766673))))) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 130304007577645)) (leaf 44562194537)) (.fork (.fork (leaf 53582199) (leaf 1257824460501553204927940493436)) (leaf 65427854778423))) (.fork (.fork (.fork (leaf 4440549) (leaf 140204578660475)) (leaf 457201197817)) (.fork (leaf 56171187) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 136905372803301)) (leaf 437334549187)) (.fork (leaf 55040553) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 4506097) (leaf 1015176725534081272640691126410)) (leaf 473980461859)) (.fork (leaf 57629541) (leaf 118207768879239)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 125909316690019)) (leaf 41206341687)) (.fork (.fork (leaf 52822711) (leaf 1198399711211152762293703704676)) (leaf 56631493189671))) (.fork (.fork (.fork (leaf 4440475) (leaf 139105066770555)) (leaf 454248047345)) (.fork (leaf 55941783) (leaf 97318390243373)))) (.fork (.fork (.fork (.fork (leaf 4292897) (leaf 134705544077493)) (leaf 53689057392)) (.fork (leaf 54712833) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 4489645) (leaf 985462537371051437238592258062)) (leaf 470624609051)) (.fork (leaf 57105189) (leaf 109411541508227))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 132505178579089)) (leaf 47380054034)) (.fork (leaf 53975463) (leaf 70925010313249))) (.fork (.fork (.fork (leaf 4456905) (leaf 742796666782183246296282071052)) (leaf 463107498759)) (.fork (leaf 56498907) (leaf 102814740275227)))) (.fork (.fork (.fork (.fork (leaf 4407759) (leaf 138003542139035)) (leaf 443643552467)) (.fork (leaf 55384659) (leaf 87421576536091))) (.fork (.fork (.fork (leaf 4538755) (leaf 1079557465668652625655670014100)) (leaf 11545476112387)) (.fork (leaf 58186665) (leaf 121509793800269))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 125906229502117)) (leaf 38118957065)) (.fork (.fork (leaf 5021748) (leaf 1158785629363652716748094996564)) (leaf 53330676293663))) (.fork (.fork (.fork (leaf 4424165) (leaf 139103053652125)) (leaf 452771472107)) (.fork (leaf 55777923) (leaf 96218610196615)))) (.fork (.fork (.fork (.fork (leaf 4260129) (leaf 133606435217507)) (leaf 52212482138)) (.fork (leaf 54548973) (leaf 70926889607285))) (.fork (.fork (.fork (leaf 4489617) (leaf 911196408632676376074215096368)) (leaf 467537224469)) (.fork (leaf 56924943) (leaf 107211444477955))))) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 131403384971311)) (leaf 45636067449)) (.fork (leaf 53778831) (leaf 70922862534689))) (.fork (.fork (.fork (leaf 4456849) (leaf 140204713140347)) (leaf 460288582399)) (.fork (leaf 56335047) (leaf 101716973625397)))) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 138001260044443)) (leaf 440556167885)) (.fork (leaf 55204413) (leaf 85222151577731))) (.fork (.fork (.fork (leaf 4522433) (leaf 1054795642494563965795006758954)) (leaf 476933612333)) (.fork (leaf 57842559) (leaf 120406926319643)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 129207851311203)) (leaf 42686259806)) (.fork (.fork (leaf 53205321) (leaf 1228113899115955198964373520496)) (leaf 62127843418185))) (.fork (.fork (.fork (leaf 4440499) (leaf 140200686117047)) (leaf 455590388467)) (.fork (leaf 56007327) (leaf 99516339658901)))) (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 136903761928345)) (leaf 54628696190)) (.fork (leaf 54876693) (leaf 76425118900227))) (.fork (.fork (.fork (leaf 4506001) (leaf 1005271996146404660473263865878)) (leaf 472235418401)) (.fork (leaf 57285435) (leaf 114912723574861))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227361) (leaf 132506789224649)) (leaf 49796268086)) (.fork (leaf 54303183) (leaf 70926621089889))) (.fork (.fork (.fork (leaf 4473219) (leaf 747768376060085868192602603534)) (leaf 464584073995)) (.fork (leaf 56679153) (leaf 103915996749877)))) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 138004481728715)) (leaf 445254361817)) (.fork (leaf 55450203) (leaf 91819355463811))) (.fork (.fork (.fork (leaf 4555181) (leaf 1109271653573455062324326170688)) (leaf 29140078338053)) (.fork (leaf 58384681) (leaf 124801482793059))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 124805644050563)) (leaf 58384693)) (.fork (.fork (leaf 4555261) (leaf 1129071441495734758279226654792)) (leaf 35737416622125))) (.fork (.fork (.fork (leaf 4424105) (leaf 138005018271867)) (leaf 451160662759)) (.fork (leaf 55597677) (leaf 95115071037483)))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 132507057627309)) (leaf 50601672770)) (.fork (leaf 54352341) (leaf 70926889590849))) (.fork (.fork (.fork (leaf 4473269) (leaf 812149115899509319876720771140)) (leaf 465926415121)) (.fork (leaf 56728311) (leaf 105015105675311))))) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 130303738880045)) (leaf 43488321625)) (.fork (.fork (leaf 53565813) (leaf 1252872095844639916863203786938)) (leaf 62129856897071))) (.fork (.fork (.fork (leaf 4440533) (leaf 140204578398331)) (leaf 457066963705)) (.fork (leaf 56154801) (leaf 99517815234611)))) (.fork (.fork (.fork (.fork (leaf 4325719) (leaf 136905372803273)) (leaf 435992208065)) (.fork (leaf 55024167) (leaf 83022725570691))) (.fork (.fork (.fork (leaf 4506029) (leaf 1010224360840251973481320742936)) (leaf 473846227747)) (.fork (leaf 57465681) (leaf 114912858316945)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 125909316427875)) (leaf 40669405231)) (.fork (.fork (leaf 5218911) (leaf 1193447346517305449837751713954)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 4440451) (leaf 139104933028021)) (leaf 454113813233)) (.fork (leaf 55827081) (leaf 97318390046765)))) (.fork (.fork (.fork (.fork (leaf 4276489) (leaf 134702859460661)) (leaf 53286355050)) (.fork (leaf 54696447) (leaf 70927023808609))) (.fork (.fork (.fork (leaf 4489643) (leaf 985452865374135659451705769998)) (leaf 470490374939)) (.fork (leaf 57088803) (leaf 107213323526147))))) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 132504104607917)) (leaf 47245819920)) (.fork (leaf 53959077) (leaf 70925010280481))) (.fork (.fork (.fork (leaf 4456897) (leaf 732911281978543932467369525284)) (leaf 461765157637)) (.fork (leaf 56482521) (leaf 102814740209691)))) (.fork (.fork (.fork (.fork (leaf 4407743) (leaf 138003407790235)) (leaf 443509318355)) (.fork (leaf 55253571) (leaf 86322065858587))) (.fork (.fork (.fork (leaf 4530727) (leaf 1074605100974805312646807699506)) (leaf 7147429601283)) (.fork (leaf 58039191) (leaf 121509793341517))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 124808194449539)) (leaf 58399683)) (.fork (.fork (leaf 5014111) (leaf 1143928535577249675705230868622)) (leaf 52229017165851))) (.fork (.fork (.fork (leaf 4424153) (leaf 139100905971885)) (leaf 452637237995)) (.fork (leaf 55761537) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 133606032564323)) (leaf 51944013910)) (.fork (leaf 54532587) (leaf 70926889607277))) (.fork (.fork (.fork (leaf 4473317) (leaf 846815668756404478836625424406)) (leaf 467402990357)) (.fork (leaf 56908557) (leaf 106115557138605))))) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 130307497500845)) (leaf 45501833335)) (.fork (leaf 53762445) (leaf 68723570810925))) (.fork (.fork (.fork (leaf 4456847) (leaf 140204578857083)) (leaf 460154348287)) (.fork (leaf 56318661) (leaf 101716973494325)))) (.fork (.fork (.fork (.fork (leaf 4407703) (leaf 137997233135739)) (leaf 440421933773)) (.fork (leaf 55089711) (leaf 85221748859011))) (.fork (.fork (.fork (leaf 4522397) (leaf 1049843277800734667185862017064)) (leaf 476799378221)) (.fork (leaf 57826173) (leaf 120406926254107)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 601) (leaf 128108474425541)) (leaf 42682916941)) (.fork (.fork (leaf 53188935) (leaf 1228113899115955198964373258352)) (leaf 62125695688749))) (.fork (.fork (.fork (leaf 4440493) (leaf 139105067229307)) (leaf 455456154355)) (.fork (leaf 55990941) (leaf 98416693764227)))) (.fork (.fork (.fork (.fork (leaf 4309327) (leaf 136901614280857)) (leaf 54494462076)) (.fork (leaf 54860307) (leaf 72020360470531))) (.fork (.fork (.fork (leaf 4497955) (leaf 990414902064898750246514917392)) (leaf 472101184289)) (.fork (leaf 57269049) (leaf 113809185431687))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 132506789159081)) (leaf 48856629288)) (.fork (leaf 54155709) (leaf 70926621089857))) (.fork (.fork (.fork (leaf 4465183) (leaf 747768376060085868192602570766)) (leaf 464449839883)) (.fork (leaf 56548065) (leaf 103915728511021)))) (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 138004481728683)) (leaf 445120127705)) (.fork (leaf 55433817) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 4538829) (leaf 1109271653573455062323789299776)) (leaf 26941189365801)) (.fork (leaf 58383297) (leaf 121510330736797)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 124806046703747)) (leaf 58384719)) (.fork (.fork (leaf 4972718) (leaf 1138976170883397857448144502860)) (leaf 40134925950981))) (.fork (.fork (.fork (leaf 4424117) (leaf 138005018599603)) (leaf 452368769771)) (.fork (leaf 55630449) (leaf 95119231787051)))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 133605897822307)) (leaf 51407077454)) (.fork (leaf 54499815) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 4473305) (leaf 827006209981051255601953816590)) (leaf 466194883345)) (.fork (leaf 56875785) (leaf 106114751783085))))) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 130306155323469)) (leaf 44964896879)) (.fork (.fork (leaf 53598585) (leaf 2832537685053138941085243776625896084418019386)) (leaf 66524279136309))) (.fork (.fork (.fork (leaf 4440571) (leaf 140204578791547)) (leaf 457335431929)) (.fork (leaf 56187573) (leaf 100617059377319)))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 136905641074869)) (leaf 437468783299)) (.fork (leaf 55056939) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 4522393) (leaf 1020129090227928585098253926428)) (leaf 475322802985)) (.fork (leaf 57645927) (leaf 119311441272983)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 127008827564131)) (leaf 41877512257)) (.fork (.fork (leaf 53002939) (leaf 1228113899115946189564484649072)) (leaf 57731273482279))) (.fork (.fork (.fork (leaf 4440477) (leaf 139105067032699)) (leaf 454382281457)) (.fork (leaf 55958169) (leaf 97318524280879)))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 134705544192197)) (leaf 53823291506)) (.fork (leaf 54729219) (leaf 72018749857795))) (.fork (.fork (.fork (leaf 4489665) (leaf 990405230067978467210733617168)) (leaf 470758843163)) (.fork (leaf 57236277) (leaf 112711552868493))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 132505178579145)) (leaf 48051224604)) (.fork (leaf 54122937) (leaf 70926084087873))) (.fork (.fork (.fork (leaf 4456945) (leaf 747749031476021552104815771662)) (leaf 463241732871)) (.fork (leaf 56515293) (leaf 102814874558491)))) (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 138004481400955)) (leaf 443777786579)) (.fork (leaf 55401045) (leaf 89619258433539))) (.fork (.fork (.fork (leaf 4538769) (leaf 1104319288916514748262704726078)) (leaf 18144022454287)) (.fork (leaf 58203051) (leaf 121510062301261))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 125907840344261)) (leaf 39729766433)) (.fork (.fork (leaf 5021876) (leaf 1168690358751333830316596461656)) (leaf 56628003282983))) (.fork (.fork (.fork (leaf 4424177) (leaf 139104127393965)) (leaf 452905706219)) (.fork (leaf 55794309) (leaf 96218744217647)))) (.fork (.fork (.fork (.fork (leaf 4260143) (leaf 134702322327605)) (leaf 52615184480)) (.fork (leaf 54663675) (leaf 70927023743041))) (.fork (.fork (.fork (leaf 4489627) (leaf 935920755438411884356153589818)) (leaf 467671458581)) (.fork (leaf 57056031) (leaf 107211712913411))))) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 132503030833297)) (leaf 46574649350)) (.fork (leaf 53926305) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 4456857) (leaf 653673446877058986333161201670)) (leaf 461496689413)) (.fork (leaf 56351433) (leaf 101716973658265)))) (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 138001394393243)) (leaf 440690401997)) (.fork (leaf 55220799) (leaf 85222285795459))) (.fork (.fork (.fork (leaf 4522457) (leaf 1059748007188411278803332268172)) (leaf 478275953455)) (.fork (leaf 58006419) (leaf 120407060602907)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 625) (leaf 129207851573347)) (leaf 42951385169)) (.fork (.fork (leaf 53385567) (leaf 1247920940039696207939779362936)) (leaf 62129454243881))) (.fork (.fork (.fork (leaf 4440501) (leaf 140203907735727)) (leaf 455724622579)) (.fork (leaf 56122029) (leaf 99516876496949)))) (.fork (.fork (.fork (.fork (leaf 4325665) (leaf 136903762026649)) (leaf 434381398715)) (.fork (leaf 54893079) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4506025) (leaf 1010214688548219814063071363096)) (leaf 472369652513)) (.fork (leaf 57432909) (leaf 114912724033677))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 132506789388457)) (leaf 50064736314)) (.fork (leaf 54319569) (leaf 70926889525313))) (.fork (.fork (.fork (leaf 4473241) (leaf 762606125262424593148619816980)) (leaf 464718308107)) (.fork (leaf 56695539) (leaf 103915996946589)))) (.fork (.fork (.fork (.fork (leaf 4424089) (leaf 138004616012003)) (leaf 445388595929)) (.fork (leaf 55466589) (leaf 94018647187587))) (.fork (.fork (.fork (leaf 4555235) (leaf 1109271653573455062324326301760)) (leaf 31339772813353)) (.fork (leaf 58384685) (leaf 124801751244899))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h ori sub fit),(bLLLLR h ori sub fit)⟩,⟨(bLLLRL h ori sub fit),(bLLLRR h ori sub fit)⟩⟩,⟨⟨(bLLRLL h ori sub fit),(bLLRLR h ori sub fit)⟩,⟨(bLLRRL h ori sub fit),(bLLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bLRLLL h ori sub fit),(bLRLLR h ori sub fit)⟩,⟨(bLRLRL h ori sub fit),(bLRLRR h ori sub fit)⟩⟩,⟨⟨(bLRRLL h ori sub fit),(bLRRLR h ori sub fit)⟩,⟨(bLRRRL h ori sub fit),(bLRRRR h ori sub fit)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h ori sub fit),(bRLLLR h ori sub fit)⟩,⟨(bRLLRL h ori sub fit),(bRLLRR h ori sub fit)⟩⟩,⟨⟨(bRLRLL h ori sub fit),(bRLRLR h ori sub fit)⟩,⟨(bRLRRL h ori sub fit),(bRLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bRRLLL h ori sub fit),(bRRLLR h ori sub fit)⟩,⟨(bRRLRL h ori sub fit),(bRRLRR h ori sub fit)⟩⟩,⟨⟨(bRRRLL h ori sub fit),(bRRRLR h ori sub fit)⟩,⟨(bRRRRL h ori sub fit),(bRRRRR h ori sub fit)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr_0 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x5240a08275026614d41268497094a121423c83ef04b6097412b8253046e0bb41a982d304d609b416d8131024a0b84139826705ce04fc1308259028e08cc22d815107ae056c0b28289052609041e583c509f2135c07680f301b914c6003801307fa0ffc200825503a207642988253089a108412b825105c60b3c16e81e103b514c6003801307fa100412a82d705aa076c16e82cf05c6094422582568a6b004400b8019041a083c294810f0a86072416282bd049e06dc18681ad034606640c7829d02f20a442a28241024a0f241e5826704c208cc1eb83c509f2135c07680f301b9152e000800b00120054001800f000e004c008835906ca0d9c1fe83ff08020954019820b0a52043c2a18537024611bc2388495090611dc1da83f1076e11b412d825704a608d4126823705da09ac0f8813105c609cc16e813f05aa051c0ec815103a2056c0e48165057a05bc0db8177035a068c0cc818f0a9205e4148817102ce05740a98149028209d40998545024a151c133824304c20a6c119818d07ae065c0d081ab036a0aec0e382c5059a093c128830d0856103412083c9078a13fc27780b30176026a2a4c183053a063412181970a5606840e381ab057606d229cc0010016000c007835906b60d9429b8123025204bc0fb853903e208e4138813d028a053c0ac81630a9208d42a5823f076e14d411b81b304d606a4098819f04e6065409f818b028e06040a8817702b605bc0b2454b8002002c00480150006003c003801300220d9c1fe83ff0802005c00c8255041a083c294810f0a8614dc09182870a96045411783cd048614c40c68197034206ac0da81bd0a7e15040e28253038e14ec29e81cf04a207640eb844b03a20b4c12b81c9058a0b6c0e0824f05c206e418681ef035e0bac0d2825b0336125c2458191049a0a7c15e817b036e0a2c0d68167034605740cc8153031e052414e814102f20a4413a824102660f242a2812504ce098411983d7078a135c27c80dd01e603b22a5c003001e0d9c2a582430a56151c0e38125037e04ac0db8131035a09cc0d1813f0332051c0c78151030a056c0bd816505160a240b3817902ba060c0a9818d0292065c0a081a104ea06ac09981b50a5a0aec126454b8002002c00480150006003c003801306ae0d941b383fd07fe100412a8537024614c40c68197034206ac0da81bd0a7e15040e28253038e14ec29e81cf04a207640eb844b03a20b4c12b81c905b6070417081b903de06bc17581a504b6066c24b8191049a0a7c15e817b036e0a2c0d68167034605740cc8153031e052414e814102f209d4144813302ca15140ad812502a2099c0a3811d027e097c139823102620dc413582368a9300040058003001e001c009836506ce0ffc29b812306e60ed41f683d1046e08fc126824304d614c4098818d04e6065c09f81a1028e06ac0a881b502b606f429f8165038a094c144853d02f2076414e81d1031e07240cc82bd034606dc0d645378002002c1ac85430236099429b8235022a0d7c11745478002002c1ab8359079a0f3c1e8822f046208d408a8267023a097a2a2c003001e0d94095826d026208dc13983b7027e08fc0a3828902a205940ad4531853614c40bb8287047d150e000800b06ae046408b811504620d7411745418006003c1b28367037e0aec0db824d035a0fbc0d18237033209ac0c78131053a09cc0bc813f0512051c0b2815b02a114fe00480150006003c003801306ce0ff42008255093211e4226842104b6093412b825105d60aec0f781c705c20b3416d81df03b114f6003801307fa100412a853b05aa094416e844b05c6095a296c0010016000c007835706ca0fac1f78231046e097c136811d024a099a29dc009002a000c007800700260d9c20082550596075c16982db0a76095c24d848504b6093417582bb03de071c0f582cd05ba0b540ec453b8a7607bc17045398002002c003801306ae0d641fe83ff0802104c20e844707a60ddc1bc837b04a2094c12b8243045e08c411a811504be04741338125025604c409b813d028a053c0ac816302da14e40ba81b3053206a40c5819f032914e629c823f050e05dc296829b03de063429d8197036a06ac0d0453b80120054001800f06ce09540fb82eb03e2096c171849705ba093416a82bb03b20b340e3453980120054001800f06ce095424a83f104b6093417582b903de071417082cb05b60b4c0eb45378002002c1ab8359023e099408e823504be0d84118453580120054001800f000e004c1b383fd07fe100412a8495090611dc1f8853104b6095c129824d04860bac15c841503de071412882e105960b6c16981d68a57001c009840104aa1124295825705c60b72299c00700260ff41ff81d305a2076c12882d70842094a298c009002a000c007800700260d941b383ff0802095424a848308ee0fc41db825b04ae094c126823705d609ac0f7813105c209cc16d813f05a6051c0eb8151039e056c0e38165057605bc0da817703560a6c0d08197031914be001800f00220d9400b8019041a083c095826b024a08dc13383d904c208cc1cc84d68a5b0004005800700260ff41ff840104aa104c20e844707a60944129825704860b8414d82db031a0b4c0cb81d703420b2c0d581c5037a06d2295c00700260ff41ff8415083e094412982cd05aa0762294c10b0211) (q (ReplayFast.packedGroup 6 0xe742a4845f044210441fd84e10a1a02bc05d80a28a93000400482f5060a14e41a683490a6207c40fb81fb04121324124452d8002002c00480150006003c003801300220d5c1ad836506ce0ffc20082550066082c0fc81f30a52043c29b81230a7211ac29881f103ee0bc412e84ab094e1294251825704a6093411f82e503d20b7c16c81dd0a660dcc1bd835f06c208dc11c822f046209ac13a8115026204cc12f827304da04fc092814702420544131815b04660594144817905260a740c78199034606b40db82bd058e093c186824107920f2c29d45318002002c001800f06b20d6c1b283670a6e048c29881c9038206e40d781a503360644296824d057a06dc0d681a30332063c2a4817902e2059c0ae81530292050429582430a7e08d41b983b506f608dc11f823904d60a24098816504e6056c09f8151028d14fe000800b000e004c1ab835b07fa0ffc20082550a6a08e4209841d088e0ddc1bc825104a6095c117823105c6045416e825f05aa04740ec8267059a04940e3812b057604c40da8137035604f40d08145032e053c0c681590536058c0bb853e8a6b000c00783650a6e048c094812f04e209d409e8133028a053c0ac81630a6a05bc1438165047e056c1db8151046e051c135813f04e604c229ac1770a6a0a6c15d818d036a065c0d581a08a570004005835b07a6151c11c81250a8a09d4099452d8002002c00480150006003c003801306b20d6c1b283ff0802095429b8123090a11e41f683ef07e2095c1298235046e08fc171826b05ba04c416a813703b204f40a2814f02b2058c14381770a5a090c1e985470a5608e409281c704da06fc09981b704ea06b40a081a3029206640a9818f02ba06140b3817b051514b6000800b00220d6c294810f0a8614dc091829f053605ec0c6828b032e059c0d0815d0356054c0da8149028214b411c827304ea150409f8133058a051c136824f02a20494186815b04ce0594130828904660a4c12083c9079614ea296c0010016001c00983fd08260ddc128822f059a04540e3852d037e04cc0db8139035a04fc0d18147033205440c7815b053a05940bc82888a7300040058003001e001c009801106ae0d641ad836506ce0ff41ff840104aa00cc10581f903e614a4087853905e2152c11c8413083a111c1e9837706f20dec128825304ae090c1178231046a0b9408a82df04be0b5c08e81db04ce0b3c09281c9025604c409b813d028a053c0ac81630a7a0b8c16e82d503b20b340e381bf036e06b40d18199031e0a740bc817102ce05740a98149028204ec09a853f02ee0a4414d818d032e06840d581b5037a0aec161824d049e0fbc1868237048209bc1e483cb0a76049c119826904c514fe001800f06ca05bc1438165047e056c1db8151046e051c136813f027204ca29ec009002a000c007801106ca0d9c019820b03f214a408781f105d20bb412d84ad092e1254247848b04ba093411f82bd050e06dc0bb81ad0536068c0c68199032e063c0d0829d035605e40da828905760594162815b049e05441a9814704b204fc24981390a7a04cc13682368a9700040058009002a000c0078007002600441ac836506ce0ff41ff8401002e006412a8033041a083c10581f903e614a40878537024604a40978271027a05140a7815902c6152c11f828702ee14fc11a836d06de0e6c1b983ed07a208dc126824304d604c4139813f028e05440ad8165051205e414e818f0332068c0d681b7057a072429881f105d20bb412d84ad09361264245825d04ae094c17281e905be0b6416b81dd03b614cc16782c704a2093c206849106a6096422d84df09ea02bc05d809e8a7f00040058003001e001c009835706ce0ff41ff840104aa00cc10581f903e614fc1218415083e11241e683cf0a8e09441298257045e08c409282e5022a04ac16f825f02620b5c13981db027e0b3c0a381c902a207040ad81b902ca06bc14481a502f2066c0c18191031a061c0cb817d03420a340d58169036a057c0aa814b028609dc09a854d0a56071c0df82bb036e09340d6852d034604cc0cc8275031e05040c2814902f6054c145816702b9153600480150006003c008836506ce00cc10581f90a52043c0f882e905da096c2568497091e122c12e824d057a0aec0db82c5035a093c0d1830d06a6066412c818f08b6124c0c2853d052608dc120826f0a76049c119826904c514fe00480150006003c003801300220d941b383fd07fe100412a8033041607e40f98529021e150c29b8123053606340cb81a1035606d42a081c7039e075c29f853103e20bb412d849b0932125c247848b04ae094c12682e503d20b7c16c82d703ba076c29982cf0396094415f8491037206bc0d2819b03220a7c0bd828b02ce05740a98149028209d4099853d046e09ac1368131024a09cc133813f04c2051c119815102b60594144817905260a740c78199034606b40db82bd058e093c1868241079214ea29ec003001e00441b28019041e14a408783d9073a1234273852501f20414081453b8022005c00c820d041e0f5c1e284f909ae03b407980dc8a6309540f682df0a6114fe00480150006003c003801300220d941b383ff0802005c00c825500660834107820b0a52043c2a185370246072416281c1049e06e418681af034a066c0c8829f02f60a2c0b3815d02a6) (ReplayFast.packedGroup 5 0x10016002400a8003001e001c009801106ae0d641ad836506ce0ff41ff840104aa00cc10581f903e614a4087853908d614c40f881f705e2097425584a7094a128c12b8253049a08fc17282df05ae076c2998243082a0f341e783d107a6151c128822f046208d411c8125059e045409581c904be04c415e8273036e04fc0d68147034605440cc815b031e05940c2828902f605e4149828b0306059c0c6815d032e054c0d08149035605040da8275057604cc162812d04da093c0938237061a09a41df853b04c608ca299c0010016002400a8003001e001c009801106ae0d641ad836506ce0ff41ff840104aa00cc10581f903e614a4087853908d614c40f881f705e2097425584a7094a128c12b8253049a08fc17281e905be0b6416b81dd03b614cc0e582bf037206bc0d2819b03220a7c0bd828b02ce05740a98149028214b411a85430472104c1bb837904a208bc11882cf022a072412f82bd023a06dc13381ad024a068c09581990262063c09b829d027a05e40a28289029e05940ac815b02c60544143814702ee0a4409f829b027206340998197025a09b40d08127046e06ac13483bf036a098c15d8233058a14ec197824e8a87000400480150006003c0038013000a004417a836506ce0ff41ff8401002e006412a8033041a083c10581f903e614a4086810f05fa150c29b8123025204bc29c846b069a0cac29881f105d207dc0fd82f10406097425584a7094a128c12b8253049a08fc17282df05ae076c13882750a6a04f409982cf028a09440a7840d02b2058c143852b051215140b2812502b6099c0a88261028e08cc09f83d704e604c41358237077e0e742a481a30332063c14e82910a760d0c1968259097e116c23483a309ea027c06180bb01b602b406884d90a5e139c1fb81070222087229dc529021e09041e4853a8a93002400a8003001e001c009836707fe100400b8019004a0954019820d041e082c0fc81f30a52043c29c846b0a6207c417481f705e2097425584a7094a095c129824d05ca07a416f82d903ba14cc0e582bf037206b415881b7057a0b1c1278333068a152412c845f08ce088420883fb08b6138428680af0176028a295c009002a000c0078007002600441b2836707fe100400b8019004a0954019820d041e082c0fc81f30a52043c2a1853908d614c40f882e903ee0bc412e84ab094e129412b8253049a0b940f482df05b2077429981cb057e06e40bc8293053a063c0cc81a3035a0ac40db82bd058e093c1868333068a090412c83c9079611a429d823304c2099c092826d046e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_0 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_0).2 = 0x10001000100002000000000000200400200010080000000040400000281010260 := by rfl
theorem last_0 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10001000100002000000000000200400200010080000000040400000281010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_0 ok_0
set_option maxRecDepth 65536 in
private def pr_1 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x2f70005)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_1 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_1).2 = 0x280008000 := by rfl
theorem last_1 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x280008000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_1 ok_1
set_option maxRecDepth 65536 in
private def pr_2 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x8fc1008207051205940ad8151028e04fc139813102560494133811d04c2097c1198115045e0e2c1ed8107048e087418c811109760c5426383090989154600480150006003c003801306ca0ffc20082550a5e125c252848508f20fbc1f8854104ae094c11b823f03e209ac171813105ba09cc16a813f03b2051c0e88151058a056c0df8165036e0a240d6817903460a740cc818e8a9f002400a8003001e001c009836707fa0ffc20082550a660b7c20a841f089209441298257059a0b5c0ec81db05aa0b3c16e82c505c60aec0f8824d092e12942a0454d8002002c001800f06b60d941b3852f06e60ed41f6837b07a208dc11f824d0472090c13582bd026206dc13981ad027e068c0a3819902a2063c0ad829d02ca05e4144454b800e004c1fe83ff04aa14cc16f81e303ba074c16881db04a20b5c21082528a9300641078529021e09041e484f90a86035c06d80be8a5f048c000800b001e0d5c1ac836b0462045c08d811f04ca047411a825f06be0454117453d825214f4097816304e2056409e814f028914de00b8019041a083c145828902ce05e40ae818302a60a8c0a4814104f609d411d8133060e04b4122812704d2098c11983e109b514c6000800b0006003c003801300220d5c1ac837506d600641188255041e08bc08a825f023a14c40c1829d031a090c0cb841f07a2068429b82350356099c0da8125057604ac0e38131059a09cc0ec813f05aa051c16e815105c6056c0f881650a5e151c11f82890526090427d80890166024405d806d013613941ec84ee8a8f002400a8495094615022a2c00b0006003c008837506d6022429c809107ae01a4269452f802a003c00280110032083c236838f071208fc29c828909f60a4c12045318002002c0078007002600441ac836b003200341078529021e05e414881710482059c1e484fb02ba022405980d702a6024405d80db0292019c04d80bf028209d4099812d024e150c11a84d104d2107c131823307ae13bc1c785388a87002c007801700320834107836d06de137a29fc00100160054001800f000e004c002801106ae0d6c1b3837507fe10041b58017003208c412a820d041e14a4087853305be14d40dc81af034a066c0c8842b0842112c20a8413081a094c12b824304720b5c14f81db02f6074c0b9816902be05540a5814304ee04d429b824d0a7e08bc08a825f023a047c0918129025e09c409e8145029e05640b1853d0a8611b41c78387071213b40378099012202ec03e80ab09aa134c1f184da8a8700040058003001e0d641b28017003208341078529021e150c11a836d06de0dcc11b826f024e14c41498241079213ec26f80d701b602fa2a1c003001e0d942a18267047e0494145816702ba054c0a4814104ea04cc096826d024e08dc1b9852e8a7f00040058003001e00441ab835906ca0dac00c8231022e046c107835f046a09940918129025e09c409e8145029e05640b1853d0a8608fc145816702ba054c0a4814104ea04cc29f838f071608cc1308267024a04ac1368131046e09cc1ec813f09de051c04d81510176056c059816509f60a2414982408a7f00040058003001e00441ab836506d600641188117041e14fc119826104ce0494095826d026208dc13983d9027e14e40a384fb02a209040ad8293051205922a1c0010016002400a8003001e00441ab836506d600641188255022e083c24a84a3076e11b411b854103e20b8c16e82d503b207440e482bd036e06b40d18199031e0a740bc829102e209040b384fb02ba02cc0a980bb0292026c0a084ef04ea0f5c099823304da098409282668a83002400a8033041607dc17682f104b611ac12e453f8022006410783d707b614e429d84fb033209040c7829d052114f6001800f06ca05bc1438165047e056c1db8151046e051c135813f04e604c229dc003000e001400883010616095429a81b9035e068c15581ad048e06dc18c82bd03920b1c0e8824f03b20cc416a82dd05c607c40fb81fb0402081c263831509720e0425d453980160054007800500220dac04480b3012202ec037809b09de11b41c384ec8a6f00040058003001e0014008835706b20d941b580190462045c08d820f07da0fbc1f88235046e08fc132828b0246059c135815d0262054c1398149027e05040a3827502a204cc0ad826d02ca0494144826705260474130824104be08cc27d811507ae0224059822f012202ec1c5806f013613bc1c384ec8a6b002400a8003001e001c009836707fa0ffc20082550066082c29982df038207240e881d90a6a0944210844b04a6095c16a82d705ba076c17181d303e2072c0fb82ed057e0bc41268497094a096c235825c8a6b002400a8003001e001c009836707fe095429982df03c6077416782d103b6072c16b82bf04a611e41264533801200540038013080200cc10581f903e607b417281f104ae07dc176849b09560bc412d846b04b914c6000800b0006003c1ab836506d608c4117811504be047408f81230a5e0dcc1da8237047e09ac144813102ca09cc0ad813f02a2051a297c0010016003c008835906d6003411a84d104d2019c1318091046602141eb84ee8a5b002400a8003001e001c009836707fe0b3c16681c903b20af416a824d08f2094a295c00700260ff41ff8413083a094412982cd05aa0762294c10b0211) (ReplayFast.packedGroup 6 0x14cc16f854d0aa208e40bc8183031a065c0d081ab036a14d41218415083e11241e683d104a2094c12b822f046a0b5c08a81db04be04741338125025604c4139813f028e05440ad81650ab206dc0d681a30332063c0c2817b052609041e483cb0a8e09341f783f1046e08fc136828b0266059c13a815d0282054c0a445478002002c001800f00220d6c1b2837505f2005c00c8255041a083c294810f0a5e15342a882390a7a0aec0e382cd03b20b5416e82e303e2151c11f828b02ce05740a98149028209d4099812d04da049c11b826907b20e741318233078a13e404480b301ae03b404880bb01b603cc0358097017e037427384df09c2136c29b848d07ce10a41d0854109ba12742984559837e15640e345358002002c001800f000e004c002801106b20d6c1b383ff04aa00cc1058529021e14cc16f8535037206bc0d2819b0322152c2a6855104720a7c14e817b0526063c0b98241033205a41e483cb0346057c0d682b102aa06dc0a581bf0286071c13b81350a9208d42a1825305ae076c2ac855706c615141ca84250a9e093415e81c9058e074412781d9066a0ccc2aa81f103ee0bb42a381fb047e0824145852b02ce04cc0ae827502a605240a0454f8002002c001800f06b6154411c83f10a9e08fc099828b04ea059c0a0815d02a60522296c009002a000c007800700260d9c2008255059e14b40e482dd057a093424b84a5090a150412b81f105c51516000800b00120054001800f000e004c1ad8365082e005c00c820d041e14a4087854d0aa208e427c808901ae024406d8079017e137c1ce823704de049c2a2813304ea05040a4815302ba059c145823f08e2120c29f85128aaf0004005800f06ae0dac00c800d0462083c2a68551045e134408a806704be02442ab808909f1156600480150006003c003801306ce0ff42008255082a11241288257059e14b40e482dd057a0b8c12681f1092e12942a045578016000c0078007002600441b2836706ea0ff41b5800d0aa20e5c1e2823309a6098c05582690176049c049826f09a208dc20a83ef04a2093416781c90579150e00480150006003c003801306ce0ff420082550932129c23c844d08421504126825704a207c415e82e303920b7416781e103b51526000800b0006003c008837506d615341af85490a860e5c1e2807f09a60244034454580120054001800f000e004c1b383fd07fe100412a854b04d2153c12682bd03920b1c0e8824f03b20cd4199854504a61264253844d0842150412b825103e20b3c17181db05ba07822a2c0010016003c003801300220d5c1fe836b003208c412a8033041e082c294810f0a660b7c2a6855105ae15540ed81f1059e07dc176825103f610ac210840d041214ac117811504be098c11983c509f214fc1e185448a57000400580090006003c008835705ea0c141b2836b002e00641188117041a083c294810f06c614ac119826104ce0494136823707b20e7426f80af0176025c273848d07f6096c124834d099114ae0088019041e15342a883d7078a0e2c29c84f88a9f00040058009002a000c0078007002600441ab836507fa0ffc200836b003208c412a8117041e14a4087853305be15342a88497094a121423c83ef0a82095c129823703e20b5c13682e303b6049416e82670a5a0474130825104be08cc215840d022a0f5c1e2822f09f20e2c29c45518002002c00480150006003c003801306ae0d641b383fd07fe10041b5823104aa14cc16f8403080e104c20e844707a60ddc1bd825104a6095c121822f046a0b5c08a81db04be0b3c08e81c904ce04940958131026e04f40a2814f02b2058c2a88133027204fc0a3815102b605942a78179053a063c0cc81a3035a06dc0df82bd038e09342958497094a0b742a081f105c5153e12a82890a9e08fc0e385470a5607c417182dc8aa3000c007801106ca0d9c00b8019041a083c294810f0a9a04b41368127046e09a41ec83bf073a0edc1f78263047e09341198287057a06dc0d681a30332063c14e829104820f241e284f9016603b405d80f3012e026c06e84e709de10a426d454d8002002c001800f000e004c002835706b20d6c1b2836707fa0ffc1b5823104aa14cc16f854b065e0c0c12782c70a9a08d42a88239082610741e9837704a2094c121822f05ae04540ed825f059e04741628267037e04940db812b035a04c40d18137033204f40c78145053a053c0bc815902c6153c0b2815b02a2051c09f8139026609b411b83b707de08fc1268287057605dc0da829b035606340d081968a9f000c007836702de0a240bb823f05360fc40c6824d032e0aec0d081b503551546000800b001e0d5c1b582310a5e14f40bb855104860f34117811504be04741338125025604c4139813f028e05440ad81650aa605e40c1818d032e06840d581b5037a153c16145538006003c1b281710512059c11f815d076e054c11b814904da050413a81328aa3000c007800700260d9c1fe83ff0802095414d818d032e06840d581b50aa2093415e82bb036e0b140d681d103460aa40ec8199031e0a740bc855303e21554129844d0842095c12882e3059e0b740f081da8aab001c00983fd0802095429982df05ae0b540ed82dd059e0b8c128844b04ad154e000800b0006003c003835706020c2c1b58231022e14a40fb854703f6)) (q (ReplayFast.packedGroup 3 0xdac1188255022e14cc16f854b0ab2093408e826104be08cc08a822f079a0e2c1ed8243053a063c0cc81a3035a06dc2a1825305ae14ec0ed82570a5a112c12845598002002c001800f06b60d942978551047214d41f783f1046e08fc135828902620594139815b027e05440a34539802a004c0088017003208341078529021a043c2a6855107920f2c1e284f90166035c07680bb01b603cc04d80bf01ba137c26d839f084e14e423d84ee8aa70004005835b0aa208e429a812b0aa604c40b2827302b604fc0a881468a6b00040058003001e001c009801106ae0d641ad836506ce0ff41ff840106d608c412a8529021e) (q (ReplayFast.packedGroup 2 0x8d4133811d04c2097c119811507ae08bc1b183cd0716090c083829b043a063408881970a72068412081ab052206d429981c7057514d6000800b0006003c1ad83650a5e154411c853506e60ed411b823f04d60a24098816504e6056c09f8151028d14ce000800b0006003c003801306ae0d9c1fe83ff0802) (ReplayFast.packedGroup 1 0x40058003001e00441ab835906b60d9c1b58231022e14a4297854d0aa208e429e81770aa604942ac824d0a6a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_2 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_2).2 = 0x10001000100002000000000000200800200010080000000040400800281014260 := by rfl
theorem last_2 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10001000100002000000000000200800200010080000000040400800281014260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_2 ok_2
set_option maxRecDepth 65536 in
private def pr_3 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x2f70005)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_3 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_3).2 = 0x280008000 := by rfl
theorem last_3 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x280008000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_3 ok_3
set_option maxRecDepth 65536 in
private def pr_4 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x75414e808905da063c12d8199068e0d0419f834b0656068c12c824f096a06b422d82c9070e06dc15f82bd037214dc0d783930772069427c819b0482064414f82928a7f00040058009002a001c00983fd07fe100411b80330416104c20e844707a60ddc128825304ae090c11782cd05b204540ec81dd04be0b54168811d03ca099c170812503de09b40998139027e051c0a8815b02ca151c11f82890a7e05e40f3829d05c6063c0f8819903ee0bb40d182f1035a09740db84ad057a096c1638341049d151e004801500661254251825d05e207dc17581f104b60b8c1a081e7049e0b5c16281db059d1516000800b06b608dc0c1817902e2059c0ae8153029205042a2823907a60ddc121822f053604540bb825f02de04740b2826702b604940a8826d028e04cc09f81388a8b000400582370a62048c135813104e609d409f8133028e09b40a8812502b6099c0b2811d02de097c0bb8115053608bc1e682428a5b00040058007002600441ad8019046e083c294810f0a62048c135813108561054209840d048608e414e827302f204fc0b8814702ce05440ae815b02a605940a4816f028205dc1488275053604cc0c6826d032e04940d08267035609840da823305760f5c29682e103ca0b540ec81d1058a093c19b824107920f1427e84ef016602ec04d452d802200641078529021e07bc17382eb04b60d1c19f82590482116c1e284fd09de02cc05d809a8a73072416381d1049e07641a082d504b6079417581ef05c1150e000800b00120054001800f000e004c1ad837507fa0ffc11b8531024609ac098854304a2108420a841304a6090c11c82d704e6076c09f81d3028e072c0a882bf02b606e40b281af051206940bc819b053a06440c78539033202240d18091035a01b40db852d09ca0af4127849503920d0412d81d105d607640f782d505c207922a1c00100160d6c168853f0472150415e81b7035a068c0cc818f030a14ec0bd8141051605240b3815d02a515060048015000e004c1ff81c9058e0b3c12781db0682078416b81e504a60b8424c81ef05d6096a29fc0010016001c00983ff046e10741e9837704a6090c11782d7022a076c12f82cf023a072413382bd024a06dc13681ad0266068c09c8199027e063c0a3829d02a205e40ad828902c914f6000800b00120054001800f000e004c1ad837507fa0ffc11b84a70946094c11f84e505ae01b40ed809103a602240e582bf037206bc0d2819b032214e412882cf03920af40db81ad034606640c7818502f60a2c0b3815d02a605240a0853b04720f4c1bb8243045e0a7408a817904be0a2408e816504ce056c092815104da051c099813f027114ee000800b046e14c4091826b026209cc13a813f0266051c1368151024a056c1338165023a0a2412f8179022a0a7411783cd048514e6000800b000e004c008835b003208dc1078529021e14c4091826b02621054209824304720a7c139817b027e0a2c0a3816702a205740ad815302ca0524144814102f20a4c13a829d0266063c1368199024a068c13381ad04c206dc11982bd058e093c19b824107920f2c1e284f88a6b00040058009002a000c0078007002600441ad83fd07fe100400c82370066083c1058529021e14c4091826b02620da41bf83b306f20f3c1ae823f0472090c1178273022a04fc08c814702a2056c0b2828902f20a740c78199034606b40db82bd039207440ec853304ae14d425384ad04a60b6416a81dd03ca0754170853705c6079c16b81db03a60b3c0e582c704a20afc127842b081a06e41a0833d066e06bc12d81a505da066c173819104b20a7c22d817b05260a2c1208167079605740a98149028209d4099826d024a099c1308233078a13e427780b30176026a29bc007002600441fe8019046e00cc107820b03f214a408781f105d20bb412d834706820cfc12c824f08b60b1c16482d1057e09440dc842b081a06bc0d2819b03220a7c0bd8293051609040b383cb02ba054c0a4814104ea04cc136812504ce098411983c509f213bc05980bb013514d6003801307fa0ffc019825d05e207dc0f882e303ce078c0ee8535049e0b1c0e982d103b6094416b842104a514d60048015000e004c1fe8341067a0cdc29a84990842096c12882eb059e07bc0ed82e103ca078229ac003001e001c009801106ce0ff41ff8401003208dc1078529021e094c29382d505ae123c24581e503b60b840e982cf05ce072c1288259057e103422d81b9035e06940cd8191053e05ec149828b0482059c0ae81530292050413a813304da0494133826104660f1427c84ef016602ec04d453380120054003801307fa0ffc019849b0956112c226825d04a2094c17882cf05b2076c0ee82d705a2079c16381eb049e07bc1a082eb04b514c6000800b06ae0d6408f811d0a6208c41b0835d046a08bc132811502360462298c00100160d6408b825f02360454132822f06be08d2297c009002a001c00984010066082c0fc81f303da0b940f8825703ee12ac178825c8a5b002400a8003001e001c009836706ea0ffc2008033049a139415e84a3090611dc163825d04ae094c0e982f103b607dc16b81f105c6079a295c0090006003c003801306ce0ffc2008019041e00d4027804500a200f4025852b099e0d0419f84b08a5700641078351069e12c2294c10b0211) (ReplayFast.packedGroup 6 0x9d4099826d024a099c08e852a8a6b00040058003001e0d641b3828902f214d411a83ed07a2093412182bd053a06dc0c781ad0346066229ac009002a000c0078367046e14d4121829f053a05ec149818f051606640b381a302ba06b40a981b702920af40a0824d04ea1214099826d024a099c08e852a8a6b0004005800700260ff411b852f06a2093c20a83cd04a208bc1678115058a097c0df811d036e099c0d68125034609b40cc8133031e09d40c2814102f60524145815302ce0572294c0010016002400a8003001e001c009801106ae0d641ad836707fa00cc10581f90a52043c297835506a211ac12781f105d20bb412c825b08b6126c24c8497092a123c2458493049a08fc15f81b9035e06940cd81910a6a094416882c7057a06dc0d681a30332063c0c2817b0516059c0ae81530292050429982310a7e04fc0a3815102b605941448179053a090c1e883d3046a14ec11c453f8002002c1ac835b046e14c4091826b026204e41398133047209b41bb837b024a08bc11a8267022a047412f45338002002c1ad82370a62048c135813106f20f3c11c824304e60a7409f8179028e0a240a8816502b514d6000800b001e001c009801106ae0d641ad8019046e083c294810f0a62048c13581310a5e0d3c20a8413081a090c11c829f04e605ec09f828b028e059c0a8815d02b6054c0b28149051205041498275048204cc13681250a6a08d4133811d0a5608c41b4837f06ba08bc08a811904c208cc1e284f909de02cc05d809a8a570044297834f022e097c1308115046608bc1eb852a8a6b002c0078017003208341078529021e0db41b7839b09be13d405780bb013d14be000800b00120054001800f000e004c1ab835b06ce0ffc20082370066082c298812304d604c429781e90a6a0db41b7839b076a0fb41bd83d106be0d8411f824d0472090c117823104e6045409f825f028e05440ad8165051214cc0bc8257053a063c0cc81a3035a06dc15e81c903a2076429f82bf037206bc0d2819b03220a7c0bd82930516059c0ae81530292050413a813304da049409082630466150412982d503ca0b8429c82f104ba12b429e832f067e093c12d82c705da074c0f881db05c6079c16b453d8022005c00c820d041e14a4087824107920f2c1e284f909be035c06d80be8a73001c009801107fa00641078529021e07dc0f882e705c6079c16b81db03a60b3c29c82c704a2122c248824f081a0cf419b82590482116c1e284f909ea02cc05d809e8a83002400a800700260ff401984a70842097412882f103ee07c417181e703c615040ee82d08a7f002400a800700260ff41ff80330396074c0ed853f04a6129c210825d04a20bc416881f703ba07c40f182e303cd14fe00480150066082c16c82d703ba079c0ea82e3059207c412781f705da0d04178825b095a097229ac0010016002400a8003001e001c009835706b20d6c1fe83ff080208dc01982350a6a125c252848508f20fac1f8825d04ae094c118823f05e2045c0fb81f105c6079c16b81db03a614e40e081b9035e06940cd81910a7e090c14f817b0516059c0ae81530292050429e823908260ddc128822f059e045412f811d04ce04941368133027204fc0a3815102b605941448179053a063c0cc81a3035a06dc0df81c7058a0b3412781d906820b5412d81e505d607bc170453d8002002c00882370a62048c135813104e614ec13a813f031e04cc0a3819904da05440d1812502b606b41338165036e04741308289037e097c1198293022a0f5c11783770a560cbc19f824f04b60b1417581d103de076417081e505a914ae00180070026001400882f706020c6c20b8323002e0064106820f0a52043c295824107920f2c1e284f9011202cc0768091017603cc03c809b01ba144c26b842b081a0e2c2778387097914fe000800b000e004c1ad83fd046e10541e683d304a208bc11c82cf022a097c08e8267024a09b40998275028205240a9815d02ce0a2c0bd8185031e06640d181ad036e06fc0e382c5059a093c0ec834105aa096c0f282eb03de0b8229ac0010016000c0078007002600441ab835b06ce0dd41fe83ff0802006411b820f0a52043c298812304d604c412685350462045c2a2818d032e06840d581b50576071c29f823904e604fc0a3815102b6059429e8243082a107c22483cd04a2094c12b822f059a0b6408a81d903ba097c16a82d1023a07940e5826705c20afc09281ef037209b42a381af026608fc27281a504ea01b40cd8141012206440a48089030e054c0be815d051a059c0b4828b02be05ec14a8155030a052c0c78143033209dc0d18135035a09bc0db8127057a09a41638263049e08cc19b824107920f2c1e284f88a7b002400a800700260ffc200853d03ee07c4299825705c6079c0f181dd0a8608fc24a84770a5a094a299c009002a120c11f828902f20a740c78199034606b40db82bd0a660722296c015001e001c00983fd05c6079c16b854303b608fc0e9846f08e211b429c82bd036e06b40d18199031e14b412882cd0a8e07640f782d505c2079229ec00100120054001800f000e004c002801105e60dd418d83ff08020064019820f041607e4294810d021e0bf40fd82f103fe097425584a7094612b429e825704a608fc27281e705b20a2403682e303ba05e404881f105d2)) (q (ReplayFast.packedGroup 4 0x6b40db853504a6126422684210a8a096c12b8251058e0bb416881f103ba0b8c0f381e28a6b000c007800700260d9c1fe84010a5e0d44127853303b614ec16b82d903ce077429a81d5049a0b2415e8529058e0b8c16882570896094229dc1e9001200540038013080200cc10581f903e614bc23581ed05ca07c412b82ed0936096a295c00700260ff42008033041607e40f984150892094412b82d105ca07740f482d88a6b002400a800700261004019820b0a5e11ac24b848504b6095c17681f105c514ce000800b0006003c003801306ae0d9c1fe852f06a2093c0e982c7038206e40d781a50336064429982310a7e04fc0a3815102b605940b7854502ee14d420983d304a2090c167829b058a06340df8197036e06840d681ab034606d40cc82bb031e093414e83f102f20a2411f45358002002c1ad8535047114ce001800f06ce0ecc1f5823f049a14cc15e818f036e06640d681a28a8b002400a8003001e001c009836708f211dc20f824d047e090c15e8289036e05e40d6829d034606640c745358002002c00480150006003c003801306b20d9c1fe82370a5e0d441278535047e120c1da83f1046a09342a282bd031a06dc0cb81ad0342068c0d58199036a063c15d82c5059e094420a8243053a05e4148817102ce05740a981490282) (q (ReplayFast.packedGroup 2 0x11dc12d825704a60bb416b81f105c6079a29dc00700260ffc200853303b614ec20f844904a6095c16b82d90a56079c0ee81cb0a520b8a298c00100160d5c1ad82370a62048c135813104e614fc11c8379046114d60048015000e004c1fe83ff080200cc105852f06a211ac127828902f20a740c781990346) (ReplayFast.packedGroup 1 0x2400a800700260ffc2008033041614bc235853303b614c409f814702a2056c0b2853b048614d411f84950906))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_4 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_4).2 = 0x10000000100002000000000001200000200020080000000040400800291010260 := by rfl
theorem last_4 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000000100002000000000001200000200020080000000040400800291010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_4 ok_4
set_option maxRecDepth 65536 in
private def pr_5 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x18365001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_5 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_5).2 = 0xa0000000 := by rfl
theorem last_5 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0xa0000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_5 ok_5
set_option maxRecDepth 65536 in
private def pr_6 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x10c2a084cd070612dc1878315095e08642614541802e0834190831f095d14be00480150066082c0fb82ed05e2096c256825c8a77000c002801105ee0c0418d83230a5612f41c1853a8a6f002c00480150006003c003801306ce0ff41db83ef003208fc126820f049e12c401e804d00aa017c022805100ae019401c80470092014c02e853709420d54235852f048615040f485330a7e0b1c15e81b7035a068c0cc818f053a05e4144816502b605440a3813f0a5a101c209841d0a6a0942296c0010016000c007801106ae0d641ad837306e20edc1188235047e045c08d8265024604a4097823904e209cc09e8131028a04ac0a7812502b2099c0b18261050e08cc148852d078a09022a0c009002a001c00984010066082c0fc81f303da0b940f8825705da126c12d453f800e004c200853304ae14e40ee853c8a5b00040058003001e00441ab835906e60dc41db8019046208d411f8117041e14a408783bf02f20a44144824102ca0f2427c815b0a5a0544119814704c204fc1338273024a04c4095453d800e004c00883fd07fe0f6400c8033041e082c0fc8529021e0e741df81d305a2076c128842b0842094c16b81e705c607c417482ed04b2096c234848d09ce149407c8105020514e60048015000e004c1ff80330416078c16c81e704a60b8c24c81f105da096a296c00b0006003c00883d906e60dc400b8019001a08341078529021e0e7404480d701da024406d80f300ce02fc06e84d109be0d8c26b452f8002002c00a8003001e001c009801106ae0d641ad836707b20dcc1b883b707de00641188235047e09341078529021e0e741df841f08920f341e9852f045e08e41638115057a097c0db811d035a099c0d18125033204ac0c78131030a09cc0bd813f0516051c0b3815102ba056c0a9816502920a240a0829304ea090409983c9025a049c134826304660f1427c80890166024405d807b012e148c24684e68a6f000400580090006003c0038013000a00441ab835906b60bcc1b3831b07fe10041ec837306e20edc1f780170032009c1188235047e0934106820f0a52043408782fd073a0efc267834d06960d2419584b5070e14c40f4853304ae14ec29b83cd07a614bc1178239058e045415e825f036e04740d68267034604940cc812b031e04c40c28273027e051c0a8815b02ca0a240bc8293030609040c683c9078e065c27c81a10166035c15780bb01b6025c05f84e709c20fec111852d049114de000800b0006003c003801300220d5c1ac835b06ce0ffc1ec837306e20edc1f78019046208d411f824d022e083c294810f077e090c29b842b0842104c206825304720b640ee81d505920afc0dc81af034a066c0c8829f0a7208cc1308267024a04ac0988273027e051c0a8815b02ca0a24149824107920f1c27784f9013602ec059453980220e6429c453b8006001c00282f706020c6c1918017041a14a42958107097608741878317022212bc18e84cc8a73002c001800f000e001400882f706020c6c19183d906e60dc400b801900460034106820f0a52043c1df852b09de021404d80910176019c05684d109b6135c10f838b099a0c5c25d45378002002c00480150006003c003801300220d5c1ac835b06ce0ff41ec837306e20edc1f78017003208c411a823f049a045c08d8265024604a40978033041a083c294810f073a0efc1288535094e107412e823905e209c40fb813d03e20514171814f03ce05640f1816303ba0a1c16882c7057a06dc0d681a30332063c14e817905220a2412081650792056c0a88147027e09cc098812b024a099c08e826104be08cc08a83c5045e13e406b80ed01b603cc05f80dd09be0d8c26b45358002002c001800f000e004c008835706b20d9c1ff83d906e60dc41db83ef002e00641188235047e0934106820f0a52043c1ce83bf04a60b640ee82d1058e0af40db81ad034606640c7829d02f20a240b2815b02a2051c09f8139026604b409382690a6a100c1bb822f022a097c08e826304ce08cc092812b026204dc09e8145029e05640b18287052209041e483c509f202cc07680bb01e6025c04d80dd09ce13bc21484da8a6b00040058003001e001c009801106ae0d641ad841706e60dc41db8019046208d411f8117023609940918129025e083c294810f077e08e4289827104e601e409e8131012205140958089029e04940ac826702c609841438233052209041e483c509f114ce000800b0006003c003801300220d5c1ac835b06ce0ff41ff83d906e60dc41db83ef002e00641188235047e093408b811b04ca048c094812f041a083c294810f073a0efc224844708961134121823904a2094c13882d9027a07740a282d1029e0b1c0ac82bd02c606dc14381ad034606640c7829d02f20a44144824102ca0f240ad8151028e04fc139813102560494133811d04c2097c1198115078a08bc27c80d701da036c07980bf01ba137c1b184d68a63002400a800700261004019820b03f207cc0f682e503e2095c0fb84ab05e20972297c00700260ff41ff84010066082c0fc81f3082a107c224825104a6095c16882e503ba07a416c452d80020bd4182802504421322295c0090006003c003801306ce0ffc2008019041e00d4027804500a200f4025852b099e0d0419f84b08a5700641078351069e12c2294c10b0211) (ReplayFast.packedGroup 4 0x93408b811b04ca048c094812f041a083c294810d021e0bf41df8533049e14dc1a7833f06760cb429784cf03e200e4022803b007e010c2a0853b0a62077412b82e30a7a079c16382bd036e06b40d18199031e0a740bc828902ca056c0a88147027e14e411c827104e604f413c8131028a04ac0a7812502b2099c0b1811d04c20a1c12f823302ee04541cc829b045e06341c5819709ae068403e80ad019a06ac04880bb01b606d403c809b01820aec16281d103b214ac23f847b09de0e8411d830f096514ae0048003001e001c009800500220d9c17b830106360ffc200841706460f6400b820d0a52043c1df852b0a6614dc1a7833f067614bc2678039008a00ec021853b04a6144c16a842b081a079427782e107220e1c17384b704b20c3c22d84e9047514e6000800b0006003c003801306ae0d641b383fd07fe0dcc1b883b707de08c411a823f049a14cc1278413083a0ddc1288253045e0b5c08a81db04be0b3c08e82c504ce0aec09281b5025606ac09881a1026e065c09e818d028a0a6c0a7817702b20a1c0b14531800e004c1ff84010a6614dc1a7833f0a6207a416c853904a6113412b453380020024001800f000e004c0028011060a0d9c17b830106360ffc2008323002e0084106852b06720d441a08333099e00e4022803b0082)) (q (ReplayFast.packedGroup 3 0x8e4171811503ce097c16b811d03b6099c1678125058a04ac15d8131036a09cc0d5813f0342051c0cb8151031a056c0c1816502f20a22294c0010016002400a8003001e001c009835706b20d6c1b383fd07fe0dcc1b883b707de08c411a823f049a045c08d8265024604a409780330a66093c29b834f067e090c294849b0956111c225844d04b6097411c825104a60bc413882eb027a07bc0a281eb029e079c0ac82d702c6076c14382cf02ee0b1414d82bb031a06d40cb81ab034114a6000800b00120054001800f000e004c002801106ae0d641ad836706360ffc20083d906e60dc41db83ef002e00641188235047e) (q (ReplayFast.packedGroup 1 0xd5c1ac835b06ce0ff41ff840106e60dc41db83ef046208d411f824d0a66093c29b834f067e14bc0f88529082a107c22483cd07a609441298257045e) (ReplayFast.packedGroup 0 0x10016000c00780070026))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_6 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_6).2 = 0x10001000100002000000000002200000200020080000000040400800291010260 := by rfl
theorem last_6 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10001000100002000000000002200000200020080000000040400800291010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_6 ok_6
set_option maxRecDepth 65536 in
private def pr_7 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x18365001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_7 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_7).2 = 0xa0000000 := by rfl
theorem last_7 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0xa0000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_7 ok_7
set_option maxRecDepth 65536 in
private def pr_8 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x14ac23783cb077e08fc1208237052a09b4145813302ce04e40ae827b02a60522295c003001e0d94298823304c609a4093826f046e0edc2958289047d14ce001800f06ce094429e81dd05a2072c0b9828d02f608fc14f83f1032209340cd82bf034a06e40d745318022110c00b8019041a083c1eb843509de136c04d80bb015914ae001800f00220d9c22182510a7a077416881cb07b20fbc277824d01360afc05d81b9016606bc29581a50482066c1498191053d14de000800b0006003c003801300220d5c1ac835b06ca0d9c1ff8401002e006411d8251041a083c294810f0a7e046c29e81dd05a2072c0e181bb0362069c0ce8193031205fc11c8537083e11241e683cf07a2094c12b822f046208d408a852f04be14b4098812504e609ec0a4815302ba059c29885330a7208dc1ec839d076e0fbc11f824d05160afc0dc81af034a066c0c8818702fa0a54146824102d20f2427c815f016603b40aa80bb01e6052c04b80dd04fa139c13a83f70266136c0968233024e09a4131453980120054001800f06ce08ec1288033041609b4099827504fa052c0aa815f02d205cc0bd8185031e06640d181ad036e14e411f849509460fc412682bd03920b3c0ed82d703ce0b8c0f881f705da0bc412d846b04b914e60088017003208ec128820d041e14a4087853d03ba0b440e581c3037606c40d3819d032606240bf828f051a05ac14b81610482055c1e484f9029a03b413f80f304ee037409a826f024e09a4131823307ae10d426d4531802a000c007801106ca08ec1288529021e14f40ee82d10396070c0dd81b1034e06740c9818908de0f2c1df823f048208dc14b826d051a04cc0b4827502be09f40aa814a8a6f0054001800f00220d9411d82510a52043c29e81dd05a2072c0e181bb0362069c0ce819304860a8429b846f07960efc11f8241046e0a5429a828b0262059c139815d04f6054c0a445378002002c001800f00220d641b380170032003411d8251041a083c294810f0a7e046c29e81dd05a2072c29b83d9073a0dcc1b883b707de08d411f824d04ca0afc09181b9025206bc09781a504e2066c13c8191028e0a7c0a8817b02b60a2c0b28167051205741498153048205241e484f904f6022406b80ed04e6024406d80f30262019c05f80dd0256134426f812506c6099c26b8261046514de000800b0006003c1ac83650476094429f811b0a7a077416881cb038606ec0d881a7033a064c11b8535026209cc13d814902a605740b385370a620d7c11a8265024614e411f853b0516024414a80890a56090229ac00100160d6429f811b04d614bc091811504ca08bc1af82348a7b002400a800700260ffc019820b0a7a07a416c853504a607c424c84a703ee0bb4178825b08d6097229fc00100160d5c08c8117022a08c41ae822e8a7b002400a800700261004019820b03f207cc0f682e503e2095c0fb82ed093612ac178825b08d6097229dc009002a000c007800700260dd420b806d00f2139424284790a2514e600480150006003c003801306ca0d9c1ff8401082e08ec1288033041607e40f9848308ee0fc41db825704a6144c126823705ca01e413581e9012204c416c808904e60774295827b05a209040a481cb02a60afc0ae81b902ce06bc0b881a50526066c0c8829e8a6700040058003001e001c009835706b20d941ff840104760944019820b03f207cc11781150232046c297813104e609ec0a4815302ba059c29b84090816107c22483cf07a214b41298257046208d409282e504be07a416c81dd05a2072c2998173051605a411f815f076e055411b814b04da09f413a81328a67002400a8003001e0d9c1288033041605ec0c2818f0332068c0d681b70a6608fc24a84a307e2093415e81c9059e076c16b81e705c607c40fb82ed05e2096c235825c8a67000c007836506ce08ec147816b02c2055c0a6827f04ee04d429980a1017602cc2958241052e0a54146818702d206440af819b02aa06940a581af04fa06e413a82bf0266093413683ef046d14ce00a8003001e00441b28367088608ec299813304ea09f40a5815502be05a4146817d030e06440cd81a5035e06e415f824d08ea0fbc283823707ae09bc119812704d2098a299c003001e00441b28443025a09b4093823704d20f641318505086a08ca29bc00b001e005c00c820d041e14a40878243054214c429b823f05160a5412083c909f214cc06b836d06de036c05f84de8a6f002c00480150006003c0038013082e00342418477076a144c26880ff020a03d2298c0010016000c00783590a52043c1d98361047e08d41458531052a0f241204535800e004c1ff840103c60b640f3825305c6113412b453380160064006820f048613441508067052a0244120808909f114c6000800b0006003c1ad8365002e006411d820d041e0da41b5837107660de41e78237047e08e41218273054209ec0be8149051a054c0b4815d02be059c0aa828b02960a5413e824104ea13e409980ed04da03cc09280dd04ce135c13082328a5f00040058003001e0d5c1ac836502560494297811d04be08c41b88361046e08d4135812304c914be000800b0006003c1ac8365023e099c091823504d60dcc11b452d8002002c1ab8359079e0f44118823504be099c08e452b8032083c294810f079213e2294c10b0211) (q (ReplayFast.packedGroup 5 0x4c413c852f028e04540a8822f02b60f340b2824305120a740bc45298002002c001800f002600441ab835906ca0d9c11d82510a52043c29e81dd05a214dc197824f058e14ac11f8535046e0efc1b9837107de08d4118824d057a06dc0d681a30332063c0c2817b0516059c0ae8153029209ec09c8133025a049c1348403080e0ddc117811504be098c119842f0a6114d6000800b06ae0d6c11d82510a7a07741688537065e093c16381c1037206bc0d2819b032214ac11f8535026214b411c83d306ee0de4121822f04620a7c08a817b04be0a2c08e81670a66057413d8153029114b6000800b0476094429e81dd05a214dc197824f058e07040dc81af034a066c0c8818702fa14ac11f828d02d2057c0aa814b04fa09cc13a827b026605241368153024a05740b3828b02f60a7c12183cd0a5a0454117452b8002002c00480150006003c003801300220d5c1ac835b06ca0d9c20b8017003208ec128820d041e14f40ee82d10a6e0cbc12782c708de120c23b83b507660fc41db846d046a08c41268237057a06dc0d681a30332063c0c2817b02e605a40af8155029609f409d813504de049c134852b04660f5c21784350a62136c201807d0472024413a80790266144c13683cd024a08bc29681148a570004005835b0a7e0984131826704be049408a826d045e04cc1bb8275047114de000800b0006003c008835906b60d941b3823b04a214fc29e81dd05a2072c0e181bb0362069c0ce8193031214dc219842f048208cc14b82610a5608fc1da83f1076e08d4126823704ce0afc29a8125037204c413681af0a6604cc0d2827b033605240c88153030e057414a816702e605c40b4829302be0a7c0aa824302960f4c13e8275047114ae000800b0006003c1ac835b06ca0d9c11d82510a7a077416881cb051a05a40af8155029609f409d81350a5608dc1b983ef046a093413382bf024a06e409581af0262069409b819b04f206440a3818702a20a540ad828b02ca059c144815d0526054c14f8149048609ec1e98273047114ae000800b06ae0d6411d82510a7a077416881cb038606ec0d881a7033a064c29a826f0262049c299827b0292054c0ae816705160a541508243079a0f3c1e8822f046208d408a826904c6097a299c00100160d641ad813904e604cc11c826d06f6049413382348a6f000400580150006003c009801106ae0d641b2823b04a214a4087853f023614f40ee82d10396070c0dd81b1034e06740c985370806101c1e9837706f20dec121822f046208d4150811502fa14bc12f8131023a04dc1338279024a051c0a8815b02ca14cc0b4815f02aa052c13e813b026a) (ReplayFast.packedGroup 2 0x2002c001800f06b20d6c1b283670476094429f811b0a7a07741688537065e093c163852b047e14d411b837307de08d41268265057a048c0db8129035a04bc0d18199031e06140bd828b02ce05740a9814904f614a411c827304e2)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_8 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_8).2 = 0x10002001100002000000001000200000200000090000000040400010281010260 := by rfl
theorem last_8 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10002001100002000000001000200000200000090000000040400010281010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_8 ok_8
set_option maxRecDepth 65536 in
private def pr_9 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x11bc1df8547046d14ae00a8003001e004418383650886005c00c820d041e11d41f783f1046e08fc136828d026605a413a815f028205540a4814b02a6050c0ae827702ce04d4145826f02f6049c0c28269054a098c1228233086e136c28480ad017602822a1c009002a000c007836506ce09441268543046e09b40998275028205240a9815d02ce05c40bc8183031a065c0d081ab036a0aec0e382cd03b20b540f282e10a56151c24a853303e20b8c0f382d703b60b3c0e482bd036e06b40d18199031e06140bd854102e604d40b4827702be050c0aa814a8a8f000c0078375047e1394146806d02d202440af807d02aa15140a582330286098c13b8269026a09bc09345438006003c008830708860944019820b03f214a4087839d076e08fc1448179030606340cb81a1035606d415d81c7059a076416a81e505c214ac2a185450466098c1348127025a04cc13a81410292054c0ae8167051605ec0c2818f054a066412281a3086e06b428b81b708c60af40e482c7059e093c0ed82d703ce0b8c0f882e903ee0964178835304b9151600b8019041a083c21a84da8a870054001800f06ca0064107807d015a024405d807b012e148c24684e68a57002400a8003001e001c009800500220c1c1b382f706020c3c17d83ff0802110c12884a1093e12ec027820100a207ec02581f7099e07c417382e303ce0b5c0ed82cf03920b1415e824f036e0d140d68259034606641518245086e118c28b454180120054001800f06ca0d9c00b801904a20834107846f08e2125425183f1076e14cc126823703e20aec136826f05c604cc09381e704ea09a416b814104c6076c0a48233059e054c21a84db058a057406e824f02ce03cc186817101da13ec14982408a77002c00480150006003c003801300220d941b3840108860064128820f048614ec2018407088e095c29e81b9035e06940cd8191053e05ec29f8133027204fc0a3815102b605940b78177053606340cb81a1035606d42a0823304c609a4093852b047e11bc238849509460fc41db84ef0a66093411b809b03e20aec13780bb05c604d405981e702760b5c0a081db02920b3c0a982c502ba093c0b3830d02e213ec14982408a570054001800f00220d941b384430032083c294810f05160a240b381790526057414e8153031e05240cc8141034604ec0d68135036e09bc11b83bf073a0edc1f784ef0a56093404d84a9057a02ec16380b3049e0c3427d82408a830054001800f00220c1c1ba8443002e0064106820f0a52043408784350a2e136c03e80ad019a024405d80db00da026c05080bf09de11bc1de83c1077e08fc27084e5051211d423981790a120a7420c82a5048914fe001800f00220d942218017003208341078529021e04b41368127046e09a41df826309de08cc04d8435017602b426d453d80120054001800f06ce09440e082bf039209341678497094a076c29982d703e20b8c0f3453b8002002c00480150006003c003801300220d6c1b38375082e0064006820f0a52043c11c84d104e6019c05e80f5027e024406d8105028e022406780ff02a2144c0ad84850906059412684e5047e0a2415f83bf02f206e414e81af031e06940cc819b034606440d6829f036e0a4c15e82c7049e0c3412083c909f114e60048015000e004c2008033041607e40f981ed05ca07c412b849b095614ca29ac0010016002400a8003001e001c009801106b60d9c2008443002e00641288033041a083c10581f903e6120424c84a708f211dc226841f083a11f423d824d047e095c121823905ca07a429981f10a5a077416881cb057e06e40d781a50336064414f817b0516059c0ae81530292050413a8133025a049c29a822f022a14c429b8233085e10d428c84db0202041407b45378002002c001800f06ae0d641b2852f04c2098c12f823106e20d8411b823504da049413345318002002c001800f06b20d940908269024a08d41368373046d14d6000800b00220d64297835d06be08d429a8433085e08cc1308267024a04ac0988273027e051c0a8815b02ca0a240bc8293053a09040c7832f0332093c0d182c7035a0af40db45358016000c007800500220c1c1b2837505ee0c04185830f05f6110c00b8019005208341078529021a043c17e852f0a6a023c05b80d9020214c404880bb01b60414083806d00ea01dc04b809b017e031407b821d09ca04441df839d09ce13bc1fb83f5075a136c27084df04660f9c1b183d5074a0984288850b04ce0494095813104e604fc0a3815102b605941408289047a05e417f829d031e0a940cc8245055614041238225063212cc25d803f008a00d229ac011060e110c297851b0a3210f421a824504660a94130829d04ce05e4092828902560594098815b04e605440a3813e8a67002400a8033041607dc17682f104b611ac12e45318016000c007801106ea0c0422180170032007c106820f0a520434087808f016e036407280910176036c079806d00e201cc04d80bf01da13941df839d09de0eb426f836306fa0e9427884f7042e13e2297c00100160d5c08c8117022a08c41ae822e8a5b001c00983ff0802078c16c81e704a60b8c22682568a57002c00a8003001e001c009801106ca110c00c820f0806101c20e844709de0214071809101e601ec0758523091a139a294c10b0211) (ReplayFast.packedGroup 6 0x14b40e581dd05a114f6128853903d20b6429e81dd05a2072a29fc00100160d641ad818702fa14fc11a8267024a09b40998139027e051c0a8815b02ca14c4093826904c6151412f8243022a0a7c117817b06ee08e413a81410292054c0ae816702e20a2c0bc823f053a14a40c781b7033206b40d145318002002c1ad826f0a8604d40c7813b033205040d18149035a054c0db815d02ce14a411f828d051605a40bd815f053e0554121814b07a6050c13b82388a53002400a8003001e001c009836707fe100412884950946120c23b83f10a66095c129824d03e20b8c15e81e703920b5c0ed82ce8a7f00040058003001e0d6c1da837b07a20d7c11f8239048608bc14f811502f6097c145826302ce04840ae812502a609b40a48133028209d2295c0010016002400a8003001e001c009801106ae0d641ad836506ce0ffc20b8443002e0064128820d041e14e40f4853504a60b640ee82d1039614f40dc81af034a066c0c8818702fa14ac126853f047214a411a8373076a0f441af8361046e08fc121822f04620a3414f811502d205ec12f815f051604740aa8167023e052c0ae81230286054c1358277029204c409a814104e609bc13a813f024e04cc0a385310a6e0544119815b086a136c0b2807d01ee0a24048810502f201e4080829d0a26145c24d84ab0a66152a294c0010016002400a8003001e00140088357061e0bec2218017003200a4128820d041e14a4086810f05fa14bc08d8265024604a40978271027a05140a7815902c6151c1df839d06e60dc41db8231047e0a1c0bb85410a8a097c1218115053e0a6c117817b031a0a2c0cb81a1035606d415d853b02b605440a3813f04e604c4095812504ce09842a48233093612ac21a84db0a66037407b80f3020a03b40808517044a152c14e82910a9a0cbc196824f09660b140fe82cf03f6076c16b81e703d607bc0fa82eb05de096c235825c8a9b00641078529021e09041e484f88a970c1c1288033031e0a940cc82450346118c0d681b7057a072416382cf049e076c16b81e703d607bc173825906a60d1412e825b05e20baa29dc003000a004418382f906020c3c17d8443002e0064014820d041e14a4086810f05fa0594140828902f20a4c14e818f054a066412281a3086e06b40db82b5057a0b1c127830d04820f2427c80d701da036c07980bf01ca137c28b83e5074a0894125823d05fe0c9426084b3006e011401f45418002002c0088443002e0064106820f0a52043c08e8267024a04ac0988273027e051c0a8815b02ca0a240bc85410516059c0ae81530292050413a8133025a049c1348263046610d426d80dd01ee03cc08280ed0202146429d83cd04860a7c14e8293031e06640d181ad036e0af4163824f061a09041e484f88a8300040058011060e110c00c820f0a52043c0bd8295030a0a7c0c782a50486066412283cd034610dc0d681b7057a0b1c127830d04820f2427c80ed01e6039429d85188a8f00040058009002a000c007800700260d5c1b2840104a208dc135813104e604fc0a3815102b605942a384950946120c1d9853304ae08c40f8854905c6099c0f3812505ae09b40ed8133059e09d40e48141057a05240db8153035a05740d18167033205c40c78179030a0a740c1817b048606340b98545032e05a40d0815f035605540da814b0a82050c13b81348a8f00441838017003208341078529021e14bc11f828902f2151c2a28243053e0a740bd8293031e0a941458199048a059c0d1843702ba06b40a981b702920af40a082c704ea093c099830d04da090409283c90796099c27c826101da08cc07980dd09b51516000800b06ae0f341e7822f0462097c08a45478002002c08e8267024a09b40998275028205240a9815d02ce0a2c0bd829f04860f3c1e885468a7f000400580150006003c003801300220d5c1ac8375088614a40878403080e111c1bb837906f608bc1188235022a152412f8267024a04ac29f8131026604e409f814702a2056c0b285450176025404d84ef08de0efc272454580220c1c22180ad016e151429d82330a32098c21b8269048a049c15285428a5700040058009002a000c0078007002600441ab835906b60d942008443003209441078529021e125c252848507da0fac1f783f108e614cc12b8235046208dc11f81f105c6079c16b81db059e1524133812504da04cc09c813f028e05440ad8165051205e429582390806101c1e98243053e0a74149818f0332068c0d681b7037e0b14127830d04820f241e584f909de02cc05d809a8a570004005801304ea05040a4815302ba059c145817b053e090c20483cd0a5608bc12f81148a93000400580070026105c00b8019041a083c297811d04c2097c1198115086a136c117807d06ee0f3404880790a2514f600480150006003c003801306ce100415f853d049a121412b45438002002c001800f06b60d940c2817b02e605a40af81550296050c2a1813504de08dc1db823f05120a2c0bc8167053a0574121815307a6052411c814104e9150e000800b06b604ec13b8141047205241e981530486057414e816702f205c229dc00100160054001800f000e004c008835b06ca10040158529021e089c29d8409081611241e98257047214f413981b9027e06bc0a381a502a2066c0ad819102ca061c0be852b0a86)) (q (ReplayFast.packedGroup 4 0x14bc29e81b9035e06940cd8191030e05f4299852b085e08cc1308545046a14c4118853f046e0edc11f828d02d2057c0aa814b028614b413b81348a6300040058003001e0d641ad853d037206bc0d2819b0322061c0be8545046a0ecc1bc823f04720a342968169026a057c13b81550296050a2a2c0010016000c007801106ae0d94297853d037206bc0d2819b032214cc295842f046609841b98361046e14fc118452d8006003c003801300220d941b383ff04a214bc29c81e90a7a06e40d781a50336064429985350a56094c219842f05b208cc0ee826105a2099c092812b026209cc09f814702a2056c0b2828902f214b4093826904c61514121829f053a05ec149818f051609040cc8167065e068c0ae824f035a054c16381b702920af40a0824d04ea0fbc099826d046d14b6001800f000e004c008836506ce0ffc128853903d214f40dc81af034a066c0c881870a6614d4295825308660b640ee82d1025a09bc099823704ea150c1f78141031e09340a4819902a6068c0ae81ad02ce06dc14582bd052a0b1c120832f049d14ce000800b0006003c008835706ca14bc29e81b9035e06940cd819107ae0f641b48233046e08c429f82608a7b002400a8003001e001c009836707fe094429c81e90a7a094c24c84a708f214cc12681f1057e) (q (ReplayFast.packedGroup 2 0x64429985350a56094c219842f05b208cc0ee826105a2151411a8531046214fc11b83b707de08fc126852d04720f4c1bb8243045e0a7c08a825f04c609a4093812d026604e409f814702a2056c0b282890a860a4c0c7824103320cbc0d1824f035a0b1c15e81b68a5b00040058003001e00441ab835906ca) (ReplayFast.packedGroup 1 0x10016000c0078007002600441ab835906b60d941b383ff04a214bc29c81e90a7a06e40d781a50336))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_9 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_9).2 = 0x10002001100002000000001000200000200010090000000040400820281010260 := by rfl
theorem last_9 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10002001100002000000001000200000200010090000000040400820281010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_9 ok_9
set_option maxRecDepth 65536 in
private def pr_10 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x8dc2a681e904da0f5c16c81330466077413a826305a2050413481cb0292049c0e1815304de06ec0ae81350362059c13b81a70516050c0ce817b0296064c0c281550312063c0af819902d2068c2a081ad03ce06dc171853f0aa60ba416380d7049e036c18680c10a7613ac193846104b11566000800b00120054001800f000e004c008836506ea0ffc20084310886005c128820d0a52043c1d783a1080a101c20e844707a60ddc274825304ae090c11780830162030408a80910176036c12f806d0136033408e84ef0a66099c1ec8233024a08dc131826d026614b40a0814902a605740b3817102f20a740c78199034606b40db8557047e13941458497094a05ec2aa829f03e20644171819b03ce069416b81af03b606e416781c90381155e00480150006003c1b38251092a128c1f88555049a07c415e82e30392079c16782d703b51546000800b00120054001800f000e004c008835b06ca0d9c1ff84010862005c019820d041607e40f98529021e0ebc1d082390a8e08bc08a825f023a099c0928551092a128c241847707e20edc12b8253049a08dc172826d03d204cc16c827503ba05040ea8149039a054c160815d037606c40d3819d032615540f882e303ce15040b4828302be08f40aa83a7029613a40a180c104ee036c09a80cd04de14cc093823304d2098a2aac009002a00cc10581f705da0bc412d846b04b915460058003001e001c009801106ca0ffc20084310886005c00c802704a200cc106820f041607e40f98529021e0ebc1d0823f0a92094c2a584090816112412b82e503d20b640ee82d10396070c0dd81b1034e06740c9818902fe0a3c2a883a709d202c406080df0176036c079809b0142033406b80d901ce03bc299823304c609a4093812d026609d40a0814902a605740b3828b02f606140c78199034606b40db855302d2057c0aa814b028609dc09a826f046e0f641ce84ef0a0e141427084df085a0fec21b822307ce146c230850e8aa700442188019041e14a408783af051a14fc14b82c7049e0c3427c82408aa3000c007801106ca08f42958285046e15340af83d702aa08cc0a58263028609a413b8127026a09ba29bc0010016002400a8003001e001c009835906b60d941b3841704a200cc105837107660fac1b08379079e0d7429b8237047e093411a8239048608bc042809b022a024405d811900f202b4299823304c2099c092826d026609d40a0814902a605740b3828b02f60a7c0c8819b034a06bc0dc82bf03960b440ee81e303ce14f40f881f705da0bc42a785130932129c12d846b04b9153e0048015093612ac12d846b04b914ee0088431002e0064106820f0a52043c1d783a1047e15341eb823304c609a4093826f026a09dc0a1814b02aa057c0b48541051a079c14b82e3048214ec27c846101ae13ac06d80c08a9b0054001800f00220dd42188443002e0834294810f075e0e842a6809100da139423a8507014203ec05d8105016203f4274839109dd153600884310886005c1068529021e0ebc1d08083010a13a41c884ee8a57000c007801106ea0be42188443002e0064106820f0a52043c1d783a107b20e7429584e109be0f9c26e806b0122020c04284e9072213ba2a5c00b001a13442a18067017a024406d8087019e15122a4c00b00120054001800f000e004c00883750862110c0068529021e0e8423c841f08f6134403380bd0122036c04280cf09de0f6427245478002002c00480150006003c003801300220dd420b84310886005c1068529021e0ebc1d0838d079a13a404180b1012202ec03680790136027c2a2851308f211dc23d84e507b213ba2a2c009002a000c007801300220dd4294810f075e0e8424484850906121c272839d09e9150e00580070026105c00684d10a2603d408280fe8a83002400a800700260ffc128817302f606140c78199034606b40db853f03920b3c0ed82d704a611dc20f823f04860a34150817c8a7f000c007836703820af40dc824d035e0fc40d2823f03360a340c8818702f914f6003801307fe10040f682e303d2095c16c844d04a514ee00182f9060200cc10581f903e20ba40fb825903f60ca410284c08a7300040058009002a000c0078007002600441ab836506ce100420b801700320944019820d041e082c294810f075e0e841b6836f07360dcc1da83ed06f60f441af836109be08dc11f824d048608bc118807f015e14ac08a809101760f5c12f8079013e08cc13184f50242122409282570a2609b424c84a7026614b40a0814902a605740b3828b02f60a7c0c8819b034a06bc0dc82bf03960b440ee81e303ce0b8c0f881f705da0bc412d846b04b914d6000800b06b2097c29a8115046a0d7c11745378016003c0088431088614a408783a106d20dfc2774535822e097c130811504ce08bc09280010016000c007801106b60d9400b8019041a083c294810f075e0ddc11c8275026609b411b83d9073a139c27084df07f60f942874533802210c400b8019041a083c1eb843509b514c6000800b06ae0d641e783d1046208d412f8267023914be003801307fe100420f844904a6095c16a82e103c914b6000800b06b20d6c09d8275026a08e4137837b024e09a411a452b802210c42218017041a14a408783af074202bc07380bb01e6026c06f84ef072213a2294c10b0211) (q (ReplayFast.packedGroup 6 0x14cc0d282330336098c0c88121053e04940bd826d051604cc0b3827502ba05040a981488a8700040058009002a000c0078007002600441ba84170a52043c29b846f077e150c1e68531012201b403c84e5090a144a298c00b002210c400b8019041a083c294810d021e0ebc1d08537077a01fc04184df06fa13a22a1c009002a000c0078007002600441b2836706ea1004218801704a200cc106820b03f214a408783af074214f40ee82d10a6e11bc24583bf047e08dc1178543022a11242988257024a09b40998275028205240a9815d02ce0a2c0bd8185031e06640d181ad036e06fc2ac82cf03b60b5c0f382e303e20ba4176855504b6129412684e5057a01b41638091049e020c1a284eb08c209622acc0110a52043c29b83cb03920b140e0824f03720c340d78241034a0a540cd8191030d150e0058009002a000c007801106ea0034294810f0a6e11bc1df854309a2121405e84e501b6033a29bc0010016001c009835706b20d6c1ff85370462045c2ac82390a6a14e411a854b04a6153c2a3823e8a6b14a40838535022208722a7c0010016002400a8003001e001c009835906ca1004128853d03ba0b440e581c3037606c40d3819d032612542518483076a0edc236855504ae08d411b854f03e2155c11982e3036e09840f381ad04ce15040d1812502d20664136815f031e04cc0aa8275029605040a1814904ee054c09a815d04de059c093817104d205e4131829d04be090c08a83cd045d1566000800b06b20dec2ac82348a6b00040058009002a000c007800700260d641ad836507fe1004128853d03ba0b440e581c3037606c40d3819d032608e429a82350a96094c2a284950946120c1db846d0aaa095c11b854f03e2155c11982e3036e09840f381ad04ce15040d1812502d20664136815f031e04cc0aa8275029605040a1814904ee054c09a815d04de059c093817104d205e4131829d04be090c08a83cd045d15162a2823e8a97002400a84770a9608fa29ac0010016005400780070026004420b84310886005c00c820d041e14a408783af07420db41b7839b07a2137c03f80af017e024405d80db00f2026c04f80d909ea1224289848108f614641ee84ee8a8b000c007801106ca10c400b8251041a14a408783af074214f40ee82d10396070c0dd81b1034e06740c981890a96151429a809100fa01fc041808b0a6613ac11984610876098c2a88269046e049c1378553026a06dc09d81ad0282068c0a4819902a6063c0ae818502ce05ec14545358002002c00a800f000e004c0088417002e0064106820f0a52043c1d783a100da01bc03c85350a920db41b7839b07a2137c28980af091202ec04f84f48a9300040058009002a000c0078007002600441ba84170862110c294810f074215241e685130a5e121427783d909c914d60028011070e13b22a2c0010016002400a8003001e001c009800500220dd420b843108860944294810f074214f40ee82d10396070c0dd81b1034e06740c9825f022a08bc1af83cd04860a8429785450a6a024403680790a26121427283d909de0e1c27645358016004421880170032009c128820d041e14a408783af074214f40ee82d100fa01fc04080830112022c29984eb09d208cc230843b06fa138c1118535028205240a9815d02ce0a2c0bd8295053e06440cd81a5035e06e40e082c7049e0c3427c82408a8b001c009841700de034c070809101b603cc04380c901d21514289452f800e004c20b808501aa024406d806d00f2030c2a285128a97002c00480150006003c003801300220d941b384310886005c00c8251041a083c294810f075e0e8429e81dd05a2072c23c841f08f6093412182bf037206bc0d2819b03220a7c0bd828b02ce05740a98149028209d4099812d024e09a42a7823304c2098c133825f024a0454136822f046e0f641ce84ef013602ec05780b109be0df4274454f802210c42218529021e0e841eb853309de02b405d809a8a7b002400a800700260ffc2008033041607e40f981e303ce14f40f881f705da0bc42a7825705ca07a416c82530932129c2aa4549800e004c002801107fe10042188443002e0944019820d041607e40f98529021e0ebc1d0822f0a920454129854b04be11242988257024a0b940f482d903ba0b440e581c3037606c40d3819d0326062429784eb010602c406080910176036c037809b01b2145c1ee84ef070e13b2297c005002210c42218529021e0e84230843b0a5e0f6429580db01a60354277838709d914ae05f80c70aa114be00480150006003c1b2837504a200cc11b826d026609d40a0814902a605740b3828b02f606140c78199034606b40db81bf0aa6071c04882cd00da0764272852f092e12940f7855503e20b9c171825903ce0b5c0ed82cf058a093c1a9834504ba096c17882ea8aa3000c007800500220d942188443002e0064013820d041e14a408783af07420f641ce84e109be088c1f3850f07f6139c04080eb012203cc03780e309de0e1c276455380fa02242998553046605a4131815f04d20554093814b04de050c13b81348a8f002c001800f000e004c008836507fe10042188017003a0944019820d041607e40f98529021a043c1d783a10426151c089822f0a92086c08a82530a96154412f84090816112429882150622095c092852b05ca) (ReplayFast.packedGroup 3 0xefc11f8237047215641f58361079e0d741268235048608bc15f8115037204640d7811b034a09940cd8123032209ac14f813104e604fc0a3815102b60594144817905260a74120818f065e066412781a3058e06b415e81b68ab300040058009002a000c0078007002600441ab8375001a14a4087853708de0efc11885590a8611e420f84e500da033c04880db0a6202f42684543800e004c1ff854304a51566000800b002a000c007801106ca0d9c00b801904a208341078529021a043c1d7853d03ba0b440e5853708de0ef41df823f046e0dbc1f683d106be137c1268243045e02fc15f811501b606e412f80cd035e))) (q (ReplayFast.packedGroup 2 0x8c411a80830182045412f809101b6047403680cd04ce13942998125094a08cc136855504c604cc0f8852d05c605040f3814905ae054c0ed815d059e059c0e4828b038205ec0dc829f035e06440d2819a8a7b000400580150006003c008835906b60d941b382510a52043c29e81dd05a2072c29b846f0796) (q (ReplayFast.packedGroup 1 0xd641b2837507fe1004218801704a20834294810f075e0e8429b846f09160efc11f82370a7a101420e844707a60ddc1bc837b09d2094c12b8243045e) (ReplayFast.packedGroup 0 0x10016002400a8003001e001c009801106ae))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_10 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_10).2 = 0x10002001100002000000002000200000200010090000000040400810281010260 := by rfl
theorem last_10 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10002001100002000000002000200000200010090000000040400810281010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_10 ok_10
set_option maxRecDepth 65536 in
private def pr_11 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x1b0421)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_11 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_11).2 = 0x2000000000000000000000000000000020000000000 := by rfl
theorem last_11 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_11 ok_11
set_option maxRecDepth 65536 in
private def pr_12 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x383fd0025)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_12 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_12).2 = 0xa0000000000000000000000000 := by rfl
theorem last_12 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0xa0000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_12 ok_12
set_option maxRecDepth 65536 in
private def pr_13 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x151405d80b70a8e091415282a703360a7c0d28293035e09040dc832f057e0b2412745478022111421b84410a2d1516001800f00220d942228019041e14a4087840d012e0294273848d0a860afc0dc81af034a066c1528245081e110428a4543800e004c1ff84010842112c12982570066082c0fc81f305ca07a416c81dd03aa072c16481d3049e076c16b81e705c607c417482ed04b20d1412d452b800e004c00280110842104c2228017003208341078529021e103421a852b09b601f40568091017601bc04d84ef070e13b22a0c0010016000c007800700260014008835906b60d942108413088a005c00c8239041a083c294810f081a14e429e81230a7608ec092852d047e0a2c0b3815d02a6052413d8273026209ac11b837306e208d41338261046610d429584db00fa02b404880bb00de026c277838709d914b6000800b002a000c007801106b2111400b8019041a083c294810f081a14e41da846d046a13bc133809b04c202ec11980ad086a136a29ec00100160d6429c811b023e099408e8537046914fe00480150006003c003801306ce0ffc200842108961054121825304ae00cc10581f903e60b940f482d903ba075429981bb0362069c0ce8193054205ec14a829f04820644197819b049e069416481af0372070415f82c7049a074c24b81db05ae079c17181f105d20bb412c834304b514ee000800b0006003c003801306b60d941b383ff080210842258415082608e4121825304ae00cc10581f903e60b940f482d903ba0754294810f0a6606ec0d881a7033a064c150817d025604c4139853b07920ebc11d827b0292054c0ae81670a7e05ec14a829f04820644197819b049e069416481af03720afc12683ef07e208dc11f826d051a04cc0b4827502be09f40aa814a8a7f00040058003001e001c009835b06ca104c11c8173051605a411f815f076e055411b814b04da09f413a81328a7700040058003001e001c009800500220d6c1b28367084210542098445001a08e4294810f081a14ec13a813304da08dc1ce837306e20edc1f7823f049a14fc145816702ba054c0a4827b047614f404180b1012202ec033806f01361344277852d070e13b229fc0010012000c007800700260bd4182836507fe1004210844b082a0064121825304ae00cc107820b03f207cc17281e905b207740ea8533037606c40d3819d03260a840bd8295053e06440cd81a5035e0acc0dc82bf03960b240e9824f03b60c3419a833305ae09040f384f905c602cc0f880bb03ee0bb404b81fb09ce082424683fb04b609241a684c88a770054001800f000e004c008836707fe1004210844b082a111400c824304a6095c019820f041607e40f982e503d20b640ee81d50a52043c2068533037606c40d3819d03260a8429d83f108da0934277809b017602c4059853d047609f40a5815502be05a40b9817b052a0a7c0c8819b034a06bc0dc82bf0592093c18684f9048114f60088017041a14a4087840d087e13aa29dc00b001e001c00980050022108420a8413088a005c121820d0a52043c2068533037606c40d3819d03260a840be823f051a05a40af8155029609f411d843f09d6020c05880c1012202ec06d806f01360364277851b06fe0e1c21684ec8a67002400a8003001e001c009836707fe1004210844b04a6095c019820b03f207cc17281e905b207740ea81cd058214cc24b824c8a6b000400580150006003c003801300220d6c1b282f905ee0c2c20a8413088a005c00c8023004e00ac01780310472090c106820f0a520434087840d08de0f2c24583bd08a60f041df823f0a6608dc0dd81b1034e06740c982a102fa0a340b4815f02aa052c29a812504da04cc13a814104fa052411d8153087e057427581670162030406f828b0176036c079817b014a036407380ef01e20a7c28a85170a36137c2708191054e103c208821f0872089c1f382230336091428781a5055a08b40d782470a420adc189822b0496131c265805b00ca018a29ac00100160054001800f000e004c008835906ce0ffc20084210896105422280170032090c129825700660834107820b03f207cc17281e905b207740ea85390a6214dc11a82670a6a09840a4823302a610d40ae84db02ce02b407b828b017604140bd82950142040414f82410a2e0644197841b0336093c0d282c9035e06e415f824d08ea11cc28445398002002c1ab8119022e0454118835d045d14d629a811a8a6f0004005835706be0d84117823104be0452298c531023914d6000800b000e004c008835b0826005c00c8239041a083c294810f081a0994133812304c209ac1198131086a09cc26d827b019a08ec06d843f018213aa299c009002a000c007800700260d9c1ff84010842112c12982570066082c0fc81f305ca07a416c81dd03aa07340e182c1039609340e984a503b60b5c0f382e303e207dc17682f104b611ac12e45318002002c0078359002e0064106820f0242099c131823504660dbc21a84df09b602fc06d80cc8a5f00040058003001e0d5c1b2826704d20494131826d04be08dc1b882308a5b00442228017041a14a4087840d075e10fc1c684e90162030405d80db01360364277842d0a3514ae0088445002e0064106820f0a52043c206843509b602b407b80bb020a026c08084ef085a1462294c10b0211) (ReplayFast.packedGroup 6 0xc411c824304a6095c019820b03f207cc17281e905b207740ea8529021e14e429981bb0362069c0ce8193054205f429a823304c2152c092812b026209cc09f814702a2056c0b285470a7608fc146828902d205e40af829d02aa063c0a58199034606b40db852d017602bc05a80b7017214bc145817b052a14fc14f8241045a119422d846903220a9c197851f0336093c22e81a5059209140d78307037208ec15f827d049a09d41f7813304da08da297c00100160054001800f000e004c002801106b20d6c1b2836705f20bdc18084210896104c2228017003200ac11c820d041e14a4086810f081a14e429a823304c2152c092812b026209cc09f814702a2056c29d8167050205740a98149028209ec13a823b02660c3c17d8307025a09b40938237073a0dcc1f78235049a14bc2958115048a08bc20784370882140428e850307d20f54113845d09be0ea422883b10a2a08f404680cb0122036c03d80d109ce12342918543093e0afc25d82b500b2092c032832500c21302296c0010016000c0078007002600441ad836506ce0ffc2008421089610542098445003208e4121825304ae00cc107820b03f214a4087840d0a7214d411982610a960494095813104e6151c29d8097014a14b4145816702ba054c0a4814104f609d411d8133060e09b411b839d07de139c126848d057a14ac122840f088214542348543057e06e40d781a50336064414f829304820cbc12782c703a6076c16b81e705c607c417482ed04b20d0c12d452b800e004c1ff84010842112c20a824304a6095c019820b03f207cc17281e905b207740ea8533037606c40d3819d0a8e0a9c152829f03360a4c0d28241035e0cbc0dc824f05920afa296c0010016000c0078007002600441ad836506ce0ffc20084210896105420984450472090c12982570066082c0fc81f305ca07a416c81dd03aa14a4087840d0a7214cc0dd81b1034e06740c982a10a6a08cc130854b024a151c29d817b052a14fc14f824108ca11a40c882a7065e14540cd824f081e06941648245035e0c1c0dc823b057e09f4126827507de04cc13682368a770044218853c8a8f0044219853c8a6b0044217853d800e004c20a82430a7214cc0dd81b1034e067429e817b053e0a9c29a8547048a0c1c29d81250a5a14ac119854b04c1151e00884450032007c1078529021a043c206840f0882151c05b80e5017603cc05280ed0a2a11a4228853f042e13e229ac011088a14a4086810f081a0f2c22985350a7e0c1c2328245081e151c28a80b70176029229ec00100160054001800f000e004c008835906b60d941b384150826111400b80190472090c106820f0a52043408785390a7a048c2a0854908de122c1de83bf0a6a08fc11b8307051609ac0b3813102ba09cc0a9813f0292051c0a0815104ea056c099816504da0a2409281790a620a7429b823504ce0984119843509b602b407b80bb020a028408085470a2e0914232841b054a150c0cd81a5035e06e415f824d08ea11cc28445498002002c00a8003001e001c009800500220d641ad836506ce108422584150826111400b80190472090c106820f0a52043c20685390a9208fc295828b0466059c130815d02a605240a08275026604b4093854b024a04ac29d826d02620c1c11b8273073a0dcc1b883ef027e08d412681470a5e054408a815b045e05941448179053a153405d80970132026c04e809f014e139c277848d070e148c276849f0a9e150c2a282bf08b2115c0dc851b035e03640d280db033602fc06282a509be09141ea84370a01153e00380130022112c2098445002e0064106820f0a520434087840d08ca11a428d84f501b20e8c06d84f3017e0e9426f454d800e004c1ff84010842112c20a80190486094c12b8033041e082c0fc81f305ca07a416c81dd03aa14cc0dd81b1034e067405980b70a8e091415382a5053e066c14981a5035e06e415f82c9049e0c3427c82408a97000400583590242099c131853704691526000800b002a000c0078007002600441ad836506ce0ffc2008421089610542098445003208e4121825304ae00cc107820b03f207cc17281e905b207740ea8529021e103429981bb0362069c0ce83f1076e11b4296824d046e13bc092809b0a7609b405d8307026602cc05b82750a8e05041228149054e054c14f815d02ce05c40bc8293053a0a940cd81a5035e06e415f82c9049e0c3427c82408a8300040058009002a000c0078007002600441ad836506ce105420984450472090c294810d021e10341e4845b07820eac22883af0a820c1c2a4849507e20edc236852d0a86093411b84ef024a0afc04d826d037202ec09981af016e09d40d285470282066c1228149054a054c14e815d02f205c40b345498002002c001800f000e004c1ac835b06ca104c11c8539047e0a2c0b3815d02a605240a082750266152411b826d024a0484295823304c2098c1338537046914ae005800f0022111400b8019041a083c294810f081a10d429584db06fe02b427780bb01351526000800b0006003c003801306b20d6c1b383ff080210842258415082608e4121825304ae00cc10581f903e60b940f482d903ba075429c8533037606c40d3819d06e60dc41f78235049a14ac119826104ce0494095813104e604fc0a3815102b605941448179053a)) (q (ReplayFast.packedGroup 2 0x9b40998275028205240a9815d02ce05c40bc829d031e06640d181ad036e0af429981f105c6079c16b81db03a6072c16382bf049e06e418681af04820694149819b03220a7a299c009002a00cc10581f705da0bc412d846b04b914a6000800b0006003c003801306b60d941b383ff0802108422584150826) (q (ReplayFast.packedGroup 1 0x2400a8003001e001c009835b06ca0d9c1ff84010842112c20a84130472090c12982570a7214d411982610a9604942a3849509460fc41db824d046e) (ReplayFast.packedGroup 0 0xa004429e8539077614a229cc0010016))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_13 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_13).2 = 0x10002002100002000000000000200100200010090000000040400800281010260 := by rfl
theorem last_13 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10002002100002000000000000200100200010090000000040400800281010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_13 ok_13
set_option maxRecDepth 65536 in
private def pr_14 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x5e6)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_14 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_14).2 = 0x2220 := by rfl
theorem last_14 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_14 ok_14
set_option maxRecDepth 65536 in
private def pr_15 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x9340d883ed07e2069c11a823f033a099c0c98539024a0a84183826d02fa0a54099828d048209d40b483c909f2057c076815501e6052c072827d0a2e10fc11d45358002002c00480150006003c003801300220d5c1ac835b06ca0d9c1ff840106d20f5c1ec8421089610542098231046608dc11c824304a6095c08b826102e614d40b4830702be05540a5814304ee04d413781270a56098c12f8115045e0d7c11a8267024a09b40998275028205240a9815d02ce05c41458179047e0a7424a84a307e214bc298824d033607c40d282e3035e079c0dc82d7057e076c0e981ca8a6700040058009002a000c0078007002600441ab835906b60d941b383ff08020da41eb83d90842112c20a8413046208cc11b82390486094c12b811704c214cc183853b02e605a40af81550296050c13b813504de049c295826304be0454117835f046a099c092826d026609d40a0814902a605740b38171051605e411f829d092a128c1f8818f049a06640d181ad036e0af429881f105c6079c16b81db03a6072c16382bf049e06e418681af0a5e06940cd453180120054019820b03ee0bb4178825b08d60972297c0070026001400883930772108c20a80190486083c294810f03220a9414f8245052610dc22082410a2e0f2427c80e501e603b229dc009002a001c00983ff0802108422584150486094c12b803302f60a7c0c8819b034a06bc0dc81c1039207440ec82d503ca0b8429d846b0a6e093c18683450a7214bc298819d04ba069c17881b103ee06ec0f881c305c6072c0f381d305ae076a29dc009002a000c007800700260d9c1ff84010842112c12982570066082c0fc81f305ca07a416c81dd03aa0734296824f061a14e40ce81a7036206ec0e182c1039609340e9849703b6096c16b82ed03ce07c41714539800e004c002801107260ee421184150032090c1078529021e064c15382a1048a0a5421b84410482145c1e484f901ca03cc076453380120054001800f000e004c002801106ce0ffc2008393070a0ee421184210896105400c824304a6095c019820f041607e40f982e503d20b640ee81d5039a14a4087853502f60a7c0c8819b034a06bc0dc81c1039207440ec82d503ca0b840f7853308d614b4127830d06a614e412682c1057e06ec0e581b103a6069c0ed819d05ae064c0f382a105c60a540f882e904820bb412c83c909f2096c2328469016603b405d80f3014a02a407285150a4a0fe428b45398002002c00480150006003c0038013000a00441ab835906b60d941ff840106d20f5c1ec8393070a0ee4210844b082a104c00b8019046208cc11b82390486094c12b811704c200cc106820f041614a4087849707da0fc412d8235047e0bb413381f105ce0494171825904da079c232845b02660b5c13a81db03a6072c0e181bb0362069c0ce8193054205f414a828d048205a427c815f01ae055406d814b018209f4275823a8a5b002400a8003001e001c009836707fe1004210844b04a6095c019820b03f207cc17281e905b207740ea82c70592074c15f81db049a0b5c24b81e704b60b8c17681f08a67002400a8003001e001c009836707fe1004210844b04a6095c019820b0a6e093c1868533068a14b4178825d094a12b4126825b057e0bb40e581f103a60b8c0ed81e705ad14de00480150006003c003801306ce0ffc20084210896094c12b8033041607e40f982e503d20b640ee81d5058e0b240e982bf03b6093416b84a503ce097417182f103ee07c229ac0010016000c007800700260014008835706b20d6c1b2836907ae0f641c983850846104c00b8019004e08c411982370472045c130820d041e14a4086810f02e605a40af81550296050c13b813504de049c295826304be0454117835f046a099c092826d026609d413e823b075e10fc27580b10182037c05d80db01e6029406c80e701de145c21b83df0a2a11a4227845509c2137c11183e50a1d14ce000800b0006003c0038013000a00441ab835906b60d941b383ff08020da41eb83d907260e141dc8421089610542098017003208c411982370472090c1298257022e0984019820d041e05ec14f8191033606940d781b9038207240e881d905aa0794170852f0a62097417881f703e20b9c171825903ce119416b81db03a6072c0e182bf037609340d883ed07e2069c11a823f033a099c0c98125054209b40be829502660a34120827502d213e40af80d702aa036c0a580c104fa13ac11d453180120054001800f000e004c002801106ce0ffc20083930772108c210844b082a0064121825304ae00cc107820b03f207cc17281e905b207740ea81cd094a127c12682bf0582072c0dd81d30362076c0d382d7033a079c0c982e305420ba414a82590482119427c851b01da03cc072452f80120054001800f000e004c1b383ff0802108422584150486094c12b8033041607e40f982e503d20b640ee81d5039a14a408783c908b6090412c829505ce0a840fb819305e2067412e81a7094a06c412682c1037514b600480150006003c003801306ce0ffc20084210896094c12b81f705d607c412d82e3092e079c12682d7057e076c0e981ca8a5700040058003001e001c009801106b20d6c1b283d9082608dc11c812104d2049411a826d076a04cc11f8275051605040b3814902ba054a294c10b0211) (ReplayFast.packedGroup 3 0x4c002801106ce0ffc20083930772108c210844b082a0064121825304ae00cc107820b03f207cc17281e905b207740ea81cd0a52043c2998107043a04441ee83f30a6a05ec14f8191033606940d781b90a72072c16481d3049e076c16b81e705c607c417482ed0a5e093416081bb0362069c0ce819305420a5412083c909f202cc07680bb01e602a4072851708ca116412c83450a4a096a297c009002a125c25285308a7300040058003001e001c009800500220d5c1ac835b06ca0d9c1b483d707b20e4c1dc8423082a104c00c8231046608dc11c8243022e09841078529021e14cc083821d02220f740e182bf0376)) (q (ReplayFast.packedGroup 2 0x5cc0b4815f02aa052c0a18277026a09bc093852b04c6097c08a822f06be08d4133812504da04cc13a81410292054c0ae816702e20a2c0bc823f053a125425183f1031e14c4126819903e2068c17181ad03ce06dc16b82bd03b6074c163453780120054294832f049e070429b846b0a5914a6001800f000e) (q (ReplayFast.packedGroup 1 0xd6c1b2836707fe10041b483d707b210842258415082608c411982370472090c1298257022e0984294832f049e14dc0dc81af034a066c0c8829f02f6) (ReplayFast.packedGroup 0 0x800b00120054001800f000e004c008835706b2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_15 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_15).2 = 0x10002002100002000000000000200200200010090000000040400000281010260 := by rfl
theorem last_15 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10002002100002000000000000200200200010090000000040400000281010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_15 ok_15
set_option maxRecDepth 65536 in
private def pr_16 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x5e6)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_16 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_16).2 = 0x2220 := by rfl
theorem last_16 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_16 ok_16
set_option maxRecDepth 65536 in
private def pr_17 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x383fd0025)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_17 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_17).2 = 0xa0000000000000000000000000 := by rfl
theorem last_17 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0xa0000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_17 ok_17
set_option maxRecDepth 65536 in
private def pr_18 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x2d0451)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_18 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_18).2 = 0x2000000000000000000000000000000020000000000000000000000000000 := by rfl
theorem last_18 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_18 ok_18
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
private theorem unit_pin {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have b16 : plus l z d 16 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 16 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j14.mpr trivial)
  have b8 : plus l z d 8 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 7 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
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
      exact peel_all [113,241] _ (Reuse27.last_18 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b56,b120]) rfl
    ·
      have b56 : plus l z d 56 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 56 = true ↔ (∃ i,(z i).2.val=55 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 55 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_56) (eq.mp a))
      by_cases h_114 : (∃ i,(z i).2.val=49 ∧ (z i).1≠(z 0).1)
      ·
        have b114 : plus l z d 114 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 114 = true ↔ (∃ i,(z i).2.val=49 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 49 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_114)
        by_cases h_50 : (∃ i,(z i).2.val=49 ∧ (z i).1=(z 0).1)
        ·
          have b50 : plus l z d 50 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 50 = true ↔ (∃ i,(z i).2.val=49 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 49 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_50)
          exact peel_all [101,103] _ (Reuse27.last_17 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b50,b51]) rfl
        ·
          have b50 : plus l z d 50 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 50 = true ↔ (∃ i,(z i).2.val=49 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 49 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_50) (eq.mp a))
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
              exact peel_all [5,9,13] _ (Reuse27.last_16 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl <;> simp [b2,b4,b6]) rfl
            ·
              have b6 : plus l z d 6 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 5 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_6) (eq.mp a))
              exact peel_all [5,6,9,16,24,31,33,58,66,100,103,112,129,141,153,205,224,229,241,256] _ (Reuse27.last_15 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b15,b16,b29,b33,b50,b51,b56,b64,b70,b76,b102,b112,b114,b120,b128]) rfl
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
              exact peel_all [5,9,13] _ (Reuse27.last_14 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl <;> simp [b2,b4,b6]) rfl
            ·
              have b6 : plus l z d 6 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 5 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_6) (eq.mp a))
              exact peel_all [5,6,9,16,24,31,33,47,58,66,100,103,112,129,140,153,205,224,229,241,256] _ (Reuse27.last_13 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b15,b16,b23,b29,b33,b50,b51,b56,b64,b70,b76,b102,b112,b114,b120,b128]) rfl
      ·
        have b114 : plus l z d 114 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 114 = true ↔ (∃ i,(z i).2.val=49 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 49 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_114) (eq.mp a))
        by_cases h_50 : (∃ i,(z i).2.val=49 ∧ (z i).1=(z 0).1)
        ·
          have b50 : plus l z d 50 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 50 = true ↔ (∃ i,(z i).2.val=49 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 49 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_50)
          exact peel_all [101,103] _ (Reuse27.last_12 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b50,b51]) rfl
        ·
          have b50 : plus l z d 50 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 50 = true ↔ (∃ i,(z i).2.val=49 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 49 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_50) (eq.mp a))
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
              exact peel_all [41,169] _ (Reuse27.last_11 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b20,b84]) rfl
            ·
              have b20 : plus l z d 20 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 19 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_20) (eq.mp a))
              exact peel_all [5,6,9,16,24,31,33,40,47,58,66,100,103,112,129,153,169,205,224,228,241,256] _ (Reuse27.last_10 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b15,b16,b20,b23,b29,b33,b50,b51,b56,b64,b76,b84,b102,b112,b114,b120,b128]) rfl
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
              exact peel_all [5,6,9,16,24,31,33,41,47,58,66,100,103,112,129,153,168,205,224,228,241,256] _ (Reuse27.last_9 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b15,b16,b20,b23,b29,b33,b50,b51,b56,b64,b76,b84,b102,b112,b114,b120,b128]) rfl
            ·
              have b20 : plus l z d 20 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 19 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_20) (eq.mp a))
              exact peel_all [5,6,9,16,24,31,33,40,58,66,100,103,129,153,168,205,224,228,241,256] _ (Reuse27.last_8 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b15,b16,b20,b29,b33,b50,b51,b64,b76,b84,b102,b112,b114,b120,b128]) rfl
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
          exact peel_all [29,31] _ (Reuse27.last_7 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b14,b15]) rfl
        ·
          have b14 : plus l z d 14 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 13 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_14) (eq.mp a))
          exact peel_all [5,6,9,16,24,28,31,33,47,58,66,103,113,129,153,157,205,224,240,256] _ (Reuse27.last_6 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b14,b15,b16,b23,b29,b33,b51,b56,b64,b76,b78,b102,b112,b120,b128]) rfl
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
          exact peel_all [29,31] _ (Reuse27.last_5 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b14,b15]) rfl
        ·
          have b14 : plus l z d 14 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 13 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_14) (eq.mp a))
          exact peel_all [5,6,9,16,24,28,31,33,47,58,66,103,113,129,153,156,205,224,256] _ (Reuse27.last_4 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b14,b15,b16,b23,b29,b33,b51,b56,b64,b76,b78,b102,b112,b128]) rfl
    ·
      have b56 : plus l z d 56 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 56 = true ↔ (∃ i,(z i).2.val=55 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 55 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_56) (eq.mp a))
      by_cases h_71 : (∃ i,(z i).2.val=6 ∧ (z i).1≠(z 0).1)
      ·
        have b71 : plus l z d 71 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 71 = true ↔ (∃ i,(z i).2.val=6 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 6 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_71)
        by_cases h_7 : (∃ i,(z i).2.val=6 ∧ (z i).1=(z 0).1)
        ·
          have b7 : plus l z d 7 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 7 = true ↔ (∃ i,(z i).2.val=6 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 6 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_7)
          exact peel_all [15,31,33] _ (Reuse27.last_3 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl <;> simp [b7,b15,b16]) rfl
        ·
          have b7 : plus l z d 7 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 7 = true ↔ (∃ i,(z i).2.val=6 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 6 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_7) (eq.mp a))
          exact peel_all [5,6,9,14,16,24,31,33,47,58,66,103,112,129,143,153,205,224,240,256] _ (Reuse27.last_2 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b7,b8,b12,b15,b16,b23,b29,b33,b51,b56,b64,b71,b76,b102,b112,b120,b128]) rfl
      ·
        have b71 : plus l z d 71 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 71 = true ↔ (∃ i,(z i).2.val=6 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 6 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_71) (eq.mp a))
        by_cases h_7 : (∃ i,(z i).2.val=6 ∧ (z i).1=(z 0).1)
        ·
          have b7 : plus l z d 7 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 7 = true ↔ (∃ i,(z i).2.val=6 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 6 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_7)
          exact peel_all [15,31,33] _ (Reuse27.last_1 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl <;> simp [b7,b15,b16]) rfl
        ·
          have b7 : plus l z d 7 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 7 = true ↔ (∃ i,(z i).2.val=6 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 6 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_7) (eq.mp a))
          exact peel_all [5,6,9,16,24,31,33,58,66,103,112,129,142,153,205,224,240,256] _ (Reuse27.last_0 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b15,b16,b29,b33,b51,b56,b64,b71,b76,b102,b112,b120,b128]) rfl
