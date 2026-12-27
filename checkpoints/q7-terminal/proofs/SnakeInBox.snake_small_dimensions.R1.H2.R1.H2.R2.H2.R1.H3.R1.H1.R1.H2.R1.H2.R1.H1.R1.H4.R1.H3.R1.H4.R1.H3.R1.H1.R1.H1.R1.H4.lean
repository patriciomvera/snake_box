import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 841863304062557165278745624596) (.fork (leaf 4588025) (leaf 4211067))) (.fork (.fork (leaf 4489617) (leaf 39729766433)) (.fork (leaf 4243765) (leaf 138003676356763)))) (.fork (.fork (leaf 4407807) (.fork (leaf 70926889590849) (leaf 16084282273381965851))) (.fork (.fork (leaf 56007327) (leaf 44562194537)) (.fork (leaf 68723570810925) (leaf 442166977231))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 15 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(monoC true 18 8 (by decide)),(carry (bothC h 51 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 7 14 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57842559) (.fork (leaf 130303738880045) (leaf 62129454243881))) (.fork (.fork (leaf 118209782161559) (leaf 55597677)) (.fork (leaf 713101823203087120943374598160) (leaf 97318524526761)))) (.fork (.fork (leaf 16404059292234702979) (.fork (leaf 139104396091565) (leaf 462973264647))) (.fork (.fork (leaf 140200551768223) (leaf 792339658304644127970357018656)) (.fork (leaf 1188499817268455153417691201632) (leaf 54516201))))) :=
  ⟨⟨⟨(monoC true 28 10 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(monoC true 16 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(incC true 21 42 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(monoC true 10 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4391253) (leaf 138005018271867))) (.fork (.fork (leaf 130303738617901) (leaf 68727732019293)) (.fork (leaf 125908377247941) (leaf 65427854876711)))) (.fork (.fork (leaf 51004375112) (.fork (leaf 1198399711211152762293703704676) (leaf 41206341687))) (.fork (.fork (leaf 434381398715) (leaf 21441080778755)) (.fork (leaf 1064700371882249584611865772078) (leaf 4522455))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bothC h 26 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 87421576536091) (.fork (leaf 59930162339885) (leaf 1010224360840220446634527490072))) (.fork (.fork (leaf 56318661) (leaf 689)) (.fork (leaf 113811198713999) (leaf 62127843434513)))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 475457037097)) (.fork (leaf 131403519221807) (leaf 4588029))) (.fork (.fork (leaf 96211495673895) (leaf 54225993848)) (.fork (leaf 55794309) (leaf 4407735))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (missingC h 59 (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 43219853397) (.fork (leaf 1183547452574598831010953281630) (leaf 440421933773))) (.fork (.fork (leaf 4489677) (leaf 66528440279127)) (.fork (leaf 138005018599635) (leaf 472101184289)))) (.fork (.fork (leaf 38118957065) (.fork (leaf 99509627953189) (leaf 4473219))) (.fork (.fork (leaf 34636831121435) (leaf 4538825)) (.fork (leaf 120409073868827) (leaf 56728311))))) :=
  ⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(incC true 6 13 3 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(incC true 27 55 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(monoC true 22 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 46732801187861) (.fork (leaf 4399639) (leaf 125909316427875))) (.fork (.fork (leaf 54860307) (leaf 95119231787051)) (.fork (leaf 1247920940039696207939779362936) (leaf 58384713)))) (.fork (.fork (leaf 139105066770555) (.fork (leaf 124807926014083) (leaf 452503003883))) (.fork (.fork (leaf 601) (leaf 52828443)) (.fork (leaf 911196409186092210184163819568) (leaf 467537224469))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 12 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 35 true (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(monoC true 1 1 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(incC true 24 49 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70926621089857) (.fork (leaf 85218258280467) (leaf 460020114175))) (.fork (.fork (leaf 673) (leaf 69823350956079)) (.fork (leaf 54139323) (leaf 44535523155985)))) (.fork (.fork (leaf 140204444672183) (.fork (leaf 4506029) (leaf 4424189))) (.fork (.fork (leaf 96211495673899) (leaf 4538837)) (.fork (leaf 69827243663423) (leaf 1005271996146404660473263865878))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(incC true 19 38 6 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 455724622579) (.fork (leaf 25840603766799) (leaf 42817151055))) (.fork (.fork (leaf 35737953542185) (leaf 123710025097375)) (.fork (leaf 53598585) (leaf 1138971334737397541162416439372)))) (.fork (.fork (.fork (leaf 4506097) (leaf 470893077275)) (.fork (leaf 67626072629275) (leaf 136903762026649))) (.fork (.fork (leaf 107213323526147) (leaf 102815008776219)) (.fork (leaf 4227393) (leaf 4563499))))) :=
  ⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54696447) (.fork (leaf 4260137) (leaf 132505178579145))) (.fork (.fork (leaf 58384681) (leaf 72020360486915)) (.fork (leaf 4489723) (leaf 1158785629363652716748094996564)))) (.fork (.fork (leaf 119311307448517) (.fork (leaf 51809779796) (leaf 55450203))) (.fork (.fork (leaf 42334217805837) (leaf 42145980485)) (.fork (leaf 435992208065) (leaf 122606218076303))))) :=
  ⟨⟨⟨(monoC true 11 5 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bothC h 33 (by decide)) (by decide +kernel))⟩,⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57285435) (.fork (leaf 4407727) (leaf 62125695672337))) (.fork (.fork (leaf 119310502109321) (leaf 4456857)) (.fork (leaf 56367819) (leaf 124801751244899)))) (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (.fork (leaf 141302345441441) (leaf 54352341))) (.fork (.fork (leaf 4587983) (leaf 62127843418129)) (.fork (leaf 476933612333) (leaf 140204578889951))))) :=
  ⟨⟨⟨(monoC true 25 9 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)) (by decide +kernel)),(monoC true 9 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 96214717030447) (.fork (leaf 70927023808577) (leaf 15976165094388424707))) (.fork (.fork (leaf 43756789853) (leaf 4407775)) (.fork (leaf 139104664330421) (leaf 4571523)))) (.fork (.fork (leaf 4538779) (.fork (leaf 48453926946) (leaf 55530505183301))) (.fork (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288)) (.fork (leaf 450892194535) (leaf 4424185))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384741) (.fork (leaf 139105067229307) (leaf 49796268086))) (.fork (.fork (leaf 4538769) (leaf 55220799)) (.fork (leaf 134702591025205) (leaf 138003407790235)))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 1163737993836125587323841855574)) (.fork (leaf 70926889525313) (leaf 15940131898786537499))) (.fork (.fork (leaf 57729796874309) (leaf 44964896879)) (.fork (leaf 35738356211743) (leaf 131406606491791))))) :=
  ⟨⟨⟨(endC h 49 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 14 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (bothC h 54 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 44535523156041) (.fork (leaf 4424109) (leaf 4440533))) (.fork (.fork (leaf 66527500754985) (leaf 55614063)) (.fork (leaf 42682916941) (leaf 31339772813353)))) (.fork (.fork (leaf 53565813) (.fork (leaf 4424177) (leaf 88521357598865))) (.fork (.fork (leaf 57465681) (leaf 22541129293831)) (.fork (leaf 132503030849709) (leaf 67626206978075))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(monoC true 16 6 (by decide))⟩,⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 5 2 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123709622493337) (.fork (leaf 703197093815532109814848192524) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 16480603444543774819) (leaf 130307497500845)) (.fork (leaf 56548065) (leaf 792339658304644129070137147440)))) (.fork (.fork (leaf 4489697) (.fork (leaf 54663675) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 130303739125805) (leaf 1252872095844639916863203786938)) (.fork (leaf 4243837) (leaf 51407077454))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 38 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4473317) (.fork (leaf 42334217707533) (leaf 623))) (.fork (.fork (leaf 53205321) (leaf 4358513)) (.fork (leaf 105014032031895) (leaf 1064685864255900868649226977326)))) (.fork (.fork (leaf 141304224751841) (.fork (leaf 62125695672361) (leaf 461496689413))) (.fork (.fork (leaf 42686259806) (leaf 70927023349823)) (.fork (leaf 4489679) (leaf 44535388905489))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(incC true 20 41 6 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58203051) (.fork (leaf 457201197817) (leaf 647))) (.fork (.fork (leaf 55528894341157) (leaf 4587981)) (.fork (leaf 136905641205941) (leaf 57662313)))) (.fork (.fork (.fork (leaf 575) (leaf 4530727)) (.fork (leaf 140203907735727) (leaf 4440475))) (.fork (.fork (leaf 464852542219) (leaf 99515801968661)) (.fork (leaf 48051224604) (leaf 127008828317795))))) :=
  ⟨⟨⟨(monoC true 30 10 (by decide)),⟨(incC true 17 35 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(monoC true 27 10 (by decide))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 990414902064898750246514917392) (.fork (leaf 4292907) (leaf 137997233119323))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 58384725)) (.fork (leaf 140204578660475) (leaf 95115071037453)))) (.fork (.fork (leaf 70926889607261) (.fork (leaf 117111747322053) (leaf 61029808365639))) (.fork (.fork (leaf 50601672770) (leaf 1079557465668652625655670014100)) (.fork (leaf 4972718) (leaf 53008689))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 41 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(monoC true 2 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (.fork (leaf 57105189) (leaf 131403384741935))) (.fork (.fork (leaf 141304358969569) (leaf 35737416622125)) (.fork (leaf 68727060930605) (leaf 15940171481205268579)))) (.fork (.fork (leaf 1208302022488926717672722595944) (.fork (leaf 56187573) (leaf 138001260109979))) (.fork (.fork (leaf 45636067449) (leaf 443643552467)) (.fork (leaf 1143928535577249675705230868558) (leaf 44535523123217))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(incC true 8 16 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136905775308983) (.fork (leaf 124805644050563) (leaf 58022805))) (.fork (.fork (leaf 4235779) (leaf 4211071)) (.fork (leaf 53823291506) (leaf 641)))) (.fork (.fork (leaf 123709890896077) (.fork (leaf 69827109511271) (leaf 4588017))) (.fork (.fork (leaf 57613155) (leaf 132503030833297)) (.fork (leaf 136904298930329) (leaf 4432411))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 10 (by decide))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4374813) (.fork (leaf 4456905) (leaf 16228415060087103611))) (.fork (.fork (leaf 464449839883) (leaf 4325697)) (.fork (leaf 129207986053219) (leaf 448207512287)))) (.fork (.fork (.fork (leaf 123709085556881) (leaf 137997098901619)) (.fork (leaf 72020360519683) (leaf 130303739076653))) (.fork (.fork (leaf 4588027) (leaf 4424133)) (.fork (leaf 52212482138) (leaf 95117218521101))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(incC true 11 22 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 110511187435657) (.fork (leaf 437334549187) (leaf 121509793800269))) (.fork (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072)) (.fork (leaf 4407711) (leaf 4506031)))) (.fork (.fork (leaf 123709622509721) (.fork (leaf 18143888236565) (leaf 69826572574823))) (.fork (.fork (leaf 16516663028424859803) (leaf 105015642808479)) (.fork (leaf 124801482776611) (leaf 1188499817268455153417153937504))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132505178595533) (.fork (leaf 931005867408065628105368862776) (leaf 62127843385361))) (.fork (.fork (leaf 58399683) (leaf 140204578824383)) (.fork (leaf 85214097530891) (leaf 136901614297269)))) (.fork (.fork (leaf 655) (.fork (leaf 4522463) (leaf 112711552868493))) (.fork (.fork (leaf 53959077) (leaf 56628540153895)) (.fork (leaf 473577759523) (leaf 583))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 101716972740661) (.fork (leaf 1223161534422098876556561989742) (leaf 56908557))) (.fork (.fork (leaf 133605897822307) (leaf 55073325)) (.fork (leaf 935920755438411884356153589818) (leaf 4497955)))) (.fork (.fork (leaf 58384761) (.fork (leaf 140204713140347) (leaf 4473315))) (.fork (.fork (leaf 4506001) (leaf 57729259741193)) (.fork (leaf 101716973494325) (leaf 593))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(endC h 59 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138003407855771) (.fork (leaf 4432411) (leaf 16079778123998781467))) (.fork (.fork (leaf 136905372803273) (leaf 665)) (.fork (leaf 35738356211759) (leaf 473846227747)))) (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 61026049810471)) (.fork (leaf 52883652708) (leaf 455456154355))) (.fork (.fork (leaf 35737953558581) (leaf 437603017411)) (.fork (leaf 68727329169461) (leaf 57449295))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(incC true 28 56 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 16 32 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(incC true 4 8 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(monoC true 26 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106114751783085) (.fork (leaf 4243763) (leaf 123709622493385))) (.fork (.fork (leaf 69826572574767) (leaf 132507057627309)) (.fork (leaf 56531679) (leaf 792339658304644129070137081888)))) (.fork (.fork (leaf 4424161) (.fork (leaf 54532587) (leaf 138004481663099))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 55401045)) (.fork (leaf 615) (leaf 35736342732817))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(monoC true 15 4 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 114912724033613) (.fork (leaf 4309361) (leaf 1064700371365736244199323451438))) (.fork (.fork (leaf 35737416605737) (leaf 68726792233005)) (.fork (leaf 16516627844052246619) (leaf 1010224360840251973481320841240)))) (.fork (.fork (leaf 139100905971885) (.fork (leaf 124801482793059) (leaf 5014110))) (.fork (.fork (leaf 54303183) (leaf 4407759)) (.fork (leaf 58186665) (leaf 62129453998121))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54494462076) (.fork (leaf 457066963705) (leaf 4456887))) (.fork (.fork (leaf 645) (leaf 53778831)) (.fork (leaf 29140078370853) (leaf 4506061)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 57645927) (leaf 68725718556749))) (.fork (.fork (leaf 569) (leaf 99509627953173)) (.fork (leaf 4497955) (leaf 4587977))))) :=
  ⟨⟨⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),⟨(incC true 17 35 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 464718308107) (leaf 54876693))) (.fork (.fork (leaf 4210987) (leaf 132505178546321)) (.fork (leaf 137997233119347) (leaf 48934106603603)))) (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 140204578857083)) (.fork (leaf 70926889607285) (leaf 124808194449539))) (.fork (.fork (leaf 55253571) (leaf 134702322458677)) (.fork (leaf 40669405231) (leaf 139103322218701))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),⟨(incC true 22 44 8 (by decide +kernel)),(monoC true 12 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 35736342749201) (.fork (leaf 911196408632676376074215096368) (leaf 57088803))) (.fork (.fork (leaf 66526426865737) (leaf 123710025179351)) (.fork (leaf 67627146567723) (leaf 16408510665058967587)))) (.fork (.fork (leaf 56171187) (.fork (leaf 138001394393243) (leaf 69823350956063))) (.fork (.fork (leaf 443509318355) (leaf 1143928535060736335292688089166)) (.fork (leaf 136905775440087) (leaf 58006419))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 24 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 19 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 8 16 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel)),(monoC true 29 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 107211175518211) (.fork (leaf 4555181) (leaf 4440573))) (.fork (.fork (leaf 4587989) (leaf 1084509830362490931464203714614)) (.fork (leaf 639) (leaf 140202833862815)))) (.fork (.fork (leaf 4342049) (.fork (leaf 1138976170883411369896697167948) (leaf 4530727))) (.fork (.fork (leaf 123705863954577) (leaf 40134925950983)) (.fork (leaf 136904298930377) (leaf 955748349207967563039883952259))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16480616639220310139) (.fork (leaf 120407194820635) (leaf 45631544647683))) (.fork (.fork (leaf 46843117578) (leaf 4260161)) (.fork (leaf 4588001) (leaf 448073278175)))) (.fork (.fork (leaf 4276521) (.fork (leaf 114912724066449) (leaf 58384685))) (.fork (.fork (leaf 72022507970563) (leaf 130304007577645)) (.fork (leaf 4522491) (leaf 4358525))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),(incC true 11 22 5 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)),(endC h 21 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 51944013910) (.fork (leaf 629) (leaf 122608365592731))) (.fork (.fork (leaf 4456879) (leaf 4358529)) (.fork (leaf 16228362279233740827) (leaf 138004616012003)))) (.fork (.fork (.fork (leaf 4473241) (leaf 461765157637)) (.fork (leaf 124802288115811) (leaf 1188499817268446144018875940960))) (.fork (.fork (leaf 985462536780692576485103419406) (leaf 931005867666333555936184696888)) (.fork (leaf 58383297) (leaf 85214231765019))))) :=
  ⟨⟨⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 15971660945005240323) (.fork (leaf 136905372803301) (leaf 55958169))) (.fork (.fork (leaf 653) (leaf 4456927)) (.fork (leaf 53942691) (leaf 56628003282983)))) (.fork (.fork (leaf 134705544077493) (.fork (leaf 99513654485013) (leaf 4596271))) (.fork (.fork (leaf 4571547) (leaf 56892171)) (.fork (leaf 129207851311203) (leaf 990414901474535384244131266576))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel)),(monoC true 18 5 (by decide))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel)),(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55056939) (.fork (leaf 95111044505643) (leaf 137996964552795))) (.fork (.fork (leaf 4391251) (leaf 4456953)) (.fork (leaf 1054795642494563965795006758954) (leaf 841863303177095435342177665044)))) (.fork (.fork (leaf 139105067163771) (.fork (leaf 95115071070253) (leaf 4325755))) (.fork (.fork (leaf 4596271) (leaf 61029942616163)) (.fork (leaf 4555235) (leaf 4571537))))) :=
  ⟨⟨⟨(monoC true 13 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 452368769771) (.fork (leaf 103915996749877) (leaf 123709890928845))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 4456943)) (.fork (leaf 85218258313243) (leaf 15935627749403353115)))) (.fork (.fork (leaf 56138415) (.fork (leaf 136901614280857) (leaf 671))) (.fork (.fork (leaf 69823350956087) (leaf 54122937)) (.fork (leaf 140204444672231) (leaf 473980461859))))) :=
  ⟨⟨⟨(incC true 14 28 4 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 19 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel)),(monoC true 8 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440493) (.fork (leaf 57731273269289) (leaf 455590388467))) (.fork (.fork (leaf 5218380) (leaf 123710025162911)) (.fork (leaf 53582199) (leaf 1138976170883411369896696709196)))) (.fork (.fork (.fork (leaf 4456945) (leaf 470758843163)) (.fork (leaf 40133315338247) (leaf 67626341195803))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 16476099295160590435)) (.fork (leaf 139104127393965) (leaf 125909315919971))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 46440415236) (.fork (leaf 792339655980340863884071403552) (leaf 4522465))) (.fork (.fork (leaf 4571535) (leaf 54680061)) (.fork (leaf 4301323) (leaf 58384669)))) (.fork (.fork (leaf 72018749874179) (.fork (leaf 97318390243373) (leaf 4407803))) (.fork (.fork (leaf 4309293) (leaf 4268551)) (.fork (leaf 56630151028807) (leaf 55433817))))) :=
  ⟨⟨⟨(carry (missingC h 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 41877512257) (.fork (leaf 435857973953) (leaf 122606218076311))) (.fork (.fork (leaf 57269049) (leaf 1064700371882249584611865968782)) (.fork (leaf 35737416605713) (leaf 812149115899509319876720771140)))) (.fork (.fork (leaf 4506089) (.fork (leaf 123709622067353) (leaf 56351433))) (.fork (.fork (leaf 5218911) (leaf 113811198828687)) (.fork (leaf 54335955) (leaf 4506063))))) :=
  ⟨⟨⟨(carry (bothC h 31 (by decide)) (by decide +kernel)),⟨(incC true 3 7 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 476799378221) (.fork (leaf 70927023808625) (leaf 136904835915977))) (.fork (.fork (leaf 55827081) (leaf 43488321625)) (.fork (leaf 440690401997) (leaf 136905641074869)))) (.fork (.fork (leaf 123705863905425) (.fork (leaf 472369652513) (leaf 40134926016521))) (.fork (.fork (leaf 68725718491165) (leaf 38655893521)) (.fork (leaf 4538755) (leaf 132507191861423))))) :=
  ⟨⟨⟨(incC true 30 61 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 17 8 (by decide)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(incC true 6 13 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel)),⟨(incC true 27 55 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4489627) (.fork (leaf 48185458718) (leaf 54431396159491))) (.fork (.fork (leaf 55024167) (leaf 4571563)) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052)))) (.fork (.fork (.fork (leaf 125907840344261) (leaf 61029808365607)) (.fork (leaf 117110136316053) (leaf 452771472107))) (.fork (.fork (leaf 4424117) (leaf 4227441)) (.fork (leaf 467805692693) (leaf 8246941245443))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 24 49 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 26941189365777) (.fork (leaf 62129722466349) (leaf 15935667331822084195))) (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 138001260044443)) (.fork (leaf 681) (leaf 96217938927759)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 475322802985) (leaf 4522493))) (.fork (.fork (leaf 4235779) (leaf 55777923)) (.fork (leaf 43085619283) (leaf 66524279119913))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel)),⟨(incC true 29 59 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54428711542787) (.fork (leaf 4424141) (leaf 69827109511255))) (.fork (.fork (leaf 138005152948451) (leaf 136903761928345)) (.fork (leaf 4440451) (leaf 4473289)))) (.fork (.fork (leaf 16223910910703919227) (.fork (leaf 56711925) (leaf 47245819920))) (.fork (.fork (leaf 4358465) (leaf 133606032564323)) (.fork (leaf 132505178579089) (leaf 137997098901611))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel)),⟨(monoC true 22 7 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 72022508003331) (.fork (leaf 1158778375661147563935220793428) (leaf 70927023825007))) (.fork (.fork (leaf 66528037642343) (leaf 42414448713)) (.fork (leaf 66528306044981) (leaf 1228113899115955196763739390064)))) (.fork (.fork (leaf 757673105447744466510940487698) (.fork (leaf 16512158879041675419) (leaf 4571545))) (.fork (.fork (leaf 56498907) (leaf 4227345)) (.fork (leaf 140200551833775) (leaf 124802288148579))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 133) (.fork (leaf 1188499817268455153417690808416) (leaf 54483429))) (.fork (.fork (leaf 114912858316945) (leaf 931005867666333557036501631032)) (.fork (leaf 478410187567) (leaf 70926889590897)))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 55990941)) (.fork (leaf 44025258081) (leaf 35738221977645))) (.fork (.fork (leaf 442032743119) (leaf 57826173)) (.fork (leaf 134702322573365) (leaf 134702322065461))))) :=
  ⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 31 62 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (bothC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 7 14 4 (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4424081) (leaf 451160662759))) (.fork (.fork (leaf 139105066262651) (leaf 4522489)) (.fork (leaf 58384765) (leaf 70925010083873)))) (.fork (.fork (leaf 64328208916533) (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051))) (.fork (.fork (leaf 97318524526737) (leaf 136904298930389)) (.fork (leaf 62129856700463) (leaf 463107498759))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(endC h 61 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4342033) (.fork (leaf 4456929) (leaf 4505999))) (.fork (.fork (leaf 58384657) (leaf 138004481400955)) (.fork (leaf 4243757) (leaf 1119166712108022117865006071876)))) (.fork (.fork (leaf 4440549) (.fork (leaf 55417431) (leaf 24740957921293))) (.fork (.fork (leaf 4555189) (leaf 41743278143)) (.fork (leaf 53188935) (leaf 4334095))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 7 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),⟨(monoC true 15 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 1 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 87421577519247) (.fork (leaf 57252663) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 141304224751857) (leaf 26941055115281)) (.fork (leaf 950815326183454880137596502112) (leaf 120406925860891)))) (.fork (.fork (leaf 16512123694669062235) (.fork (leaf 1010224359954776731096469012504) (leaf 56335047))) (.fork (.fork (leaf 124801751228515) (leaf 5014111)) (.fork (leaf 54319569) (leaf 4456911))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel)),⟨(monoC true 25 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 9 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62127843418185) (.fork (leaf 125906229502117) (leaf 476665144109))) (.fork (.fork (leaf 141304358985967) (leaf 54628696190)) (.fork (leaf 4456855) (leaf 55810695)))) (.fork (.fork (.fork (leaf 4473271) (leaf 43354087511)) (.fork (leaf 440556167885) (leaf 4538829))) (.fork (.fork (leaf 827006209981051255601953849358) (leaf 139104933028021)) (.fork (leaf 472235418401) (leaf 51132995575837))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,⟨(incC true 6 13 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 27 55 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 38521659407) (.fork (leaf 99513654517813) (leaf 4505987))) (.fork (.fork (leaf 140203907735759) (leaf 4407707)) (.fork (leaf 54893079) (leaf 132506252353681)))) (.fork (.fork (leaf 137997233119339) (.fork (leaf 1247918824308831417896466317432) (leaf 58384719))) (.fork (.fork (leaf 4243797) (leaf 140204578791547)) (.fork (leaf 70926889607277) (leaf 124808731320451))))) :=
  ⟨⟨⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 128108474425541) (.fork (leaf 452637237995) (leaf 134702322327605))) (.fork (.fork (leaf 4972590) (leaf 911196409186092210184164016176)) (.fork (leaf 467671458581) (leaf 131404458745903)))) (.fork (.fork (leaf 141304358969585) (.fork (leaf 26941189365801) (leaf 62129722662957))) (.fork (.fork (leaf 16404006515675783203) (leaf 460154348287)) (.fork (leaf 54155709) (leaf 1143923699357457876775989264462))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel)),⟨(incC true 14 28 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(incC true 24 49 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,⟨(monoC true 8 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62127843434569) (.fork (leaf 136905775440055) (leaf 4465183))) (.fork (.fork (leaf 945862961526514563876414799934) (leaf 66527500738633)) (.fork (leaf 53689057392) (leaf 455858856691)))) (.fork (.fork (leaf 43433863553039) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169))) (.fork (.fork (leaf 66524816023605) (leaf 1138976170883411369896697168012)) (.fork (leaf 4555249) (leaf 123709622395033))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407683) (.fork (leaf 4342045) (leaf 4424137))) (.fork (.fork (leaf 16476112489837125755) (leaf 56695539)) (.fork (leaf 4292929) (leaf 127008962797667)))) (.fork (.fork (.fork (leaf 54712833) (leaf 4309289)) (.fork (leaf 132506252353741) (leaf 137997233135739))) (.fork (.fork (leaf 72019286777859) (leaf 4555259)) (.fork (leaf 4391293) (leaf 100615985504407))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 11 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 92919001391241) (.fork (leaf 67627683438643) (leaf 1025081454921766890906921844766))) (.fork (.fork (leaf 141303956250849) (leaf 16223858129850556443)) (.fork (leaf 138004750229731) (leaf 4522393)))) (.fork (.fork (leaf 124801482776643) (.fork (leaf 1188499817268455151218130681952) (leaf 123709085573325))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 478275953455)) (.fork (leaf 140204578824415) (leaf 70927023743041))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 85214097530899) (.fork (leaf 132506789388489) (leaf 55974555))) (.fork (.fork (leaf 101717107974297) (leaf 43891023967)) (.fork (leaf 57809787) (leaf 39058595863)))) (.fork (.fork (leaf 762606125262424593148619816980) (.fork (leaf 881482221023039860632889884708) (leaf 133605898084451))) (.fork (.fork (leaf 451026428647) (leaf 4473337)) (.fork (leaf 58384753) (leaf 841863304062557166928214507588))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 8 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,⟨(endC h 55 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139105067032699) (.fork (leaf 124807791796355) (leaf 65427989127267))) (.fork (.fork (leaf 50064736314) (leaf 55237185)) (.fork (leaf 40266702889) (leaf 52642485)))) (.fork (.fork (leaf 911196409186092210183895384112) (.fork (leaf 112705378295821) (leaf 57072417))) (.fork (.fork (leaf 131403384938543) (leaf 56154801)) (.fork (leaf 45099130993) (leaf 35738356146207))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,⟨(carry (bothC h 19 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62127843434573) (.fork (leaf 57990033) (leaf 4489645))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 61027123585067)) (.fork (leaf 4522453) (leaf 66528037642341)))) (.fork (.fork (.fork (leaf 53286355050) (leaf 55630449)) (.fork (leaf 1138976170440675999679115264076) (leaf 4489713))) (.fork (.fork (leaf 123705863954585) (leaf 67626072694811)) (.fork (leaf 119311307448473) (leaf 4243741))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel)),⟨(monoC true 29 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 127008827564131) (.fork (leaf 4538849) (leaf 447939044063))) (.fork (.fork (leaf 4227369) (leaf 123709085556937)) (.fork (leaf 4325753) (leaf 72019286745091)))) (.fork (.fork (leaf 4440571) (.fork (leaf 4358445) (leaf 4555237))) (.fork (.fork (leaf 625) (leaf 130306155323469)) (.fork (leaf 105014032031887) (leaf 141304224686305))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62126769446957) (.fork (leaf 4424089) (leaf 461630923525))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 985462537371051437238592258062)) (.fork (leaf 4538831) (leaf 58219437)))) (.fork (.fork (leaf 140204578889967) (.fork (leaf 96211495673871) (leaf 457335431929))) (.fork (.fork (leaf 4571575) (leaf 649)) (.fork (leaf 30239724216359) (leaf 827006209981051255601953849414))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139104664461493) (.fork (leaf 577) (leaf 99509359386645))) (.fork (.fork (leaf 141303956119769) (leaf 4563499)) (.fork (leaf 4522395) (leaf 56875785)))) (.fork (.fork (leaf 46734412161093) (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888))) (.fork (.fork (leaf 55040553) (leaf 137996964618331)) (.fork (leaf 1247920940039705221737177874552) (leaf 72018481422339))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138005018534011) (.fork (leaf 97318389293101) (leaf 4260209))) (.fork (.fork (leaf 88521357615247) (leaf 141304358904033)) (.fork (leaf 62125695688749) (leaf 1010224360840251973481320742936)))) (.fork (.fork (.fork (leaf 4366867) (leaf 46173003905)) (.fork (leaf 113810124972175) (leaf 443777786579))) (.fork (.fork (leaf 124806046703747) (leaf 58039191)) (.fork (leaf 4268551) (leaf 4555261))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 643) (.fork (leaf 53762445) (leaf 54429248413699))) (.fork (.fork (leaf 4440525) (leaf 138005287166179)) (.fork (leaf 57629541) (leaf 4506057)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 464584073995) (leaf 47380054034))) (.fork (.fork (leaf 4374849) (leaf 125909316690019)) (.fork (leaf 54843921) (leaf 737863646672391243276268879882))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 6 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel)),⟨(incC true 22 44 7 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132506252353737) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522))) (.fork (.fork (leaf 58384705) (leaf 130304812884013)) (.fork (leaf 1158785629363652716749034913876) (leaf 62129454243913)))) (.fork (.fork (leaf 633) (.fork (leaf 437468783299) (leaf 66528305913909))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 57432909)) (.fork (leaf 99517815234611) (leaf 51129505521691))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 31 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),⟨(incC true 4 8 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 62129856897071) (leaf 16408563441617887363))) (.fork (.fork (leaf 132507057823917) (leaf 56515293)) (.fork (leaf 4260113) (leaf 140200551833759)))) (.fork (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 54499815) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 7129) (leaf 1262776220732490710621275799678)) (.fork (leaf 85218258296859) (leaf 657))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel)),⟨(monoC true 10 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(limitC h true),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 33538661785629) (.fork (leaf 53975463) (leaf 473711993635))) (.fork (.fork (leaf 44535120011273) (leaf 103916265447477)) (.fork (leaf 138003542139035) (leaf 112705378295877)))) (.fork (.fork (.fork (leaf 56924943) (leaf 49259331630)) (.fork (leaf 4407779) (leaf 4456849))) (.fork (.fork (leaf 95115071037483) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (leaf 4555257))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel)),⟨(monoC true 7 5 (by decide)),(incC true 28 56 9 (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 23 9 (by decide)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (.fork (leaf 4588025) (leaf 4211067))) (.fork (.fork (leaf 4489617) (leaf 39729766433)) (.fork (leaf 4243765) (leaf 138003676356763)))) (.fork (.fork (leaf 4407807) (.fork (leaf 70926889590849) (leaf 16084282273381965851))) (.fork (.fork (leaf 56007327) (leaf 44562194537)) (.fork (leaf 68723570810925) (leaf 442166977231))))) (.fork (.fork (.fork (leaf 57842559) (.fork (leaf 130303738880045) (leaf 62129454243881))) (.fork (.fork (leaf 118209782161559) (leaf 55597677)) (.fork (leaf 713101823203087120943374598160) (leaf 97318524526761)))) (.fork (.fork (leaf 16404059292234702979) (.fork (leaf 139104396091565) (leaf 462973264647))) (.fork (.fork (leaf 140200551768223) (leaf 792339658304644127970357018656)) (.fork (leaf 1188499817268455153417691201632) (leaf 54516201)))))) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4391253) (leaf 138005018271867))) (.fork (.fork (leaf 130303738617901) (leaf 68727732019293)) (.fork (leaf 125908377247941) (leaf 65427854876711)))) (.fork (.fork (leaf 51004375112) (.fork (leaf 1198399711211152762293703704676) (leaf 41206341687))) (.fork (.fork (leaf 434381398715) (leaf 21441080778755)) (.fork (leaf 1064700371882249584611865772078) (leaf 4522455))))) (.fork (.fork (.fork (leaf 87421576536091) (.fork (leaf 59930162339885) (leaf 1010224360840220446634527490072))) (.fork (.fork (leaf 56318661) (leaf 689)) (.fork (leaf 113811198713999) (leaf 62127843434513)))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 475457037097)) (.fork (leaf 131403519221807) (leaf 4588029))) (.fork (.fork (leaf 96211495673895) (leaf 54225993848)) (.fork (leaf 55794309) (leaf 4407735))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43219853397) (.fork (leaf 1183547452574598831010953281630) (leaf 440421933773))) (.fork (.fork (leaf 4489677) (leaf 66528440279127)) (.fork (leaf 138005018599635) (leaf 472101184289)))) (.fork (.fork (leaf 38118957065) (.fork (leaf 99509627953189) (leaf 4473219))) (.fork (.fork (leaf 34636831121435) (leaf 4538825)) (.fork (leaf 120409073868827) (leaf 56728311))))) (.fork (.fork (.fork (leaf 46732801187861) (.fork (leaf 4399639) (leaf 125909316427875))) (.fork (.fork (leaf 54860307) (leaf 95119231787051)) (.fork (leaf 1247920940039696207939779362936) (leaf 58384713)))) (.fork (.fork (leaf 139105066770555) (.fork (leaf 124807926014083) (leaf 452503003883))) (.fork (.fork (leaf 601) (leaf 52828443)) (.fork (leaf 911196409186092210184163819568) (leaf 467537224469)))))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (.fork (leaf 85218258280467) (leaf 460020114175))) (.fork (.fork (leaf 673) (leaf 69823350956079)) (.fork (leaf 54139323) (leaf 44535523155985)))) (.fork (.fork (leaf 140204444672183) (.fork (leaf 4506029) (leaf 4424189))) (.fork (.fork (leaf 96211495673899) (leaf 4538837)) (.fork (leaf 69827243663423) (leaf 1005271996146404660473263865878))))) (.fork (.fork (.fork (leaf 455724622579) (.fork (leaf 25840603766799) (leaf 42817151055))) (.fork (.fork (leaf 35737953542185) (leaf 123710025097375)) (.fork (leaf 53598585) (leaf 1138971334737397541162416439372)))) (.fork (.fork (.fork (leaf 4506097) (leaf 470893077275)) (.fork (leaf 67626072629275) (leaf 136903762026649))) (.fork (.fork (leaf 107213323526147) (leaf 102815008776219)) (.fork (leaf 4227393) (leaf 4563499)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54696447) (.fork (leaf 4260137) (leaf 132505178579145))) (.fork (.fork (leaf 58384681) (leaf 72020360486915)) (.fork (leaf 4489723) (leaf 1158785629363652716748094996564)))) (.fork (.fork (leaf 119311307448517) (.fork (leaf 51809779796) (leaf 55450203))) (.fork (.fork (leaf 42334217805837) (leaf 42145980485)) (.fork (leaf 435992208065) (leaf 122606218076303))))) (.fork (.fork (.fork (leaf 57285435) (.fork (leaf 4407727) (leaf 62125695672337))) (.fork (.fork (leaf 119310502109321) (leaf 4456857)) (.fork (leaf 56367819) (leaf 124801751244899)))) (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (.fork (leaf 141302345441441) (leaf 54352341))) (.fork (.fork (leaf 4587983) (leaf 62127843418129)) (.fork (leaf 476933612333) (leaf 140204578889951)))))) (.fork (.fork (.fork (.fork (leaf 96214717030447) (.fork (leaf 70927023808577) (leaf 15976165094388424707))) (.fork (.fork (leaf 43756789853) (leaf 4407775)) (.fork (leaf 139104664330421) (leaf 4571523)))) (.fork (.fork (leaf 4538779) (.fork (leaf 48453926946) (leaf 55530505183301))) (.fork (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288)) (.fork (leaf 450892194535) (leaf 4424185))))) (.fork (.fork (.fork (leaf 58384741) (.fork (leaf 139105067229307) (leaf 49796268086))) (.fork (.fork (leaf 4538769) (leaf 55220799)) (.fork (leaf 134702591025205) (leaf 138003407790235)))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 1163737993836125587323841855574)) (.fork (leaf 70926889525313) (leaf 15940131898786537499))) (.fork (.fork (leaf 57729796874309) (leaf 44964896879)) (.fork (leaf 35738356211743) (leaf 131406606491791))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44535523156041) (.fork (leaf 4424109) (leaf 4440533))) (.fork (.fork (leaf 66527500754985) (leaf 55614063)) (.fork (leaf 42682916941) (leaf 31339772813353)))) (.fork (.fork (leaf 53565813) (.fork (leaf 4424177) (leaf 88521357598865))) (.fork (.fork (leaf 57465681) (leaf 22541129293831)) (.fork (leaf 132503030849709) (leaf 67626206978075))))) (.fork (.fork (.fork (leaf 123709622493337) (.fork (leaf 703197093815532109814848192524) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 16480603444543774819) (leaf 130307497500845)) (.fork (leaf 56548065) (leaf 792339658304644129070137147440)))) (.fork (.fork (leaf 4489697) (.fork (leaf 54663675) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 130303739125805) (leaf 1252872095844639916863203786938)) (.fork (leaf 4243837) (leaf 51407077454)))))) (.fork (.fork (.fork (.fork (leaf 4473317) (.fork (leaf 42334217707533) (leaf 623))) (.fork (.fork (leaf 53205321) (leaf 4358513)) (.fork (leaf 105014032031895) (leaf 1064685864255900868649226977326)))) (.fork (.fork (leaf 141304224751841) (.fork (leaf 62125695672361) (leaf 461496689413))) (.fork (.fork (leaf 42686259806) (leaf 70927023349823)) (.fork (leaf 4489679) (leaf 44535388905489))))) (.fork (.fork (.fork (leaf 58203051) (.fork (leaf 457201197817) (leaf 647))) (.fork (.fork (leaf 55528894341157) (leaf 4587981)) (.fork (leaf 136905641205941) (leaf 57662313)))) (.fork (.fork (.fork (leaf 575) (leaf 4530727)) (.fork (leaf 140203907735727) (leaf 4440475))) (.fork (.fork (leaf 464852542219) (leaf 99515801968661)) (.fork (leaf 48051224604) (leaf 127008828317795))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 990414902064898750246514917392) (.fork (leaf 4292907) (leaf 137997233119323))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 58384725)) (.fork (leaf 140204578660475) (leaf 95115071037453)))) (.fork (.fork (leaf 70926889607261) (.fork (leaf 117111747322053) (leaf 61029808365639))) (.fork (.fork (leaf 50601672770) (leaf 1079557465668652625655670014100)) (.fork (leaf 4972718) (leaf 53008689))))) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (.fork (leaf 57105189) (leaf 131403384741935))) (.fork (.fork (leaf 141304358969569) (leaf 35737416622125)) (.fork (leaf 68727060930605) (leaf 15940171481205268579)))) (.fork (.fork (leaf 1208302022488926717672722595944) (.fork (leaf 56187573) (leaf 138001260109979))) (.fork (.fork (leaf 45636067449) (leaf 443643552467)) (.fork (leaf 1143928535577249675705230868558) (leaf 44535523123217)))))) (.fork (.fork (.fork (.fork (leaf 136905775308983) (.fork (leaf 124805644050563) (leaf 58022805))) (.fork (.fork (leaf 4235779) (leaf 4211071)) (.fork (leaf 53823291506) (leaf 641)))) (.fork (.fork (leaf 123709890896077) (.fork (leaf 69827109511271) (leaf 4588017))) (.fork (.fork (leaf 57613155) (leaf 132503030833297)) (.fork (leaf 136904298930329) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4374813) (.fork (leaf 4456905) (leaf 16228415060087103611))) (.fork (.fork (leaf 464449839883) (leaf 4325697)) (.fork (leaf 129207986053219) (leaf 448207512287)))) (.fork (.fork (.fork (leaf 123709085556881) (leaf 137997098901619)) (.fork (leaf 72020360519683) (leaf 130303739076653))) (.fork (.fork (leaf 4588027) (leaf 4424133)) (.fork (leaf 52212482138) (leaf 95117218521101))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110511187435657) (.fork (leaf 437334549187) (leaf 121509793800269))) (.fork (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072)) (.fork (leaf 4407711) (leaf 4506031)))) (.fork (.fork (leaf 123709622509721) (.fork (leaf 18143888236565) (leaf 69826572574823))) (.fork (.fork (leaf 16516663028424859803) (leaf 105015642808479)) (.fork (leaf 124801482776611) (leaf 1188499817268455153417153937504))))) (.fork (.fork (.fork (leaf 132505178595533) (.fork (leaf 931005867408065628105368862776) (leaf 62127843385361))) (.fork (.fork (leaf 58399683) (leaf 140204578824383)) (.fork (leaf 85214097530891) (leaf 136901614297269)))) (.fork (.fork (leaf 655) (.fork (leaf 4522463) (leaf 112711552868493))) (.fork (.fork (leaf 53959077) (leaf 56628540153895)) (.fork (leaf 473577759523) (leaf 583)))))) (.fork (.fork (.fork (.fork (leaf 101716972740661) (.fork (leaf 1223161534422098876556561989742) (leaf 56908557))) (.fork (.fork (leaf 133605897822307) (leaf 55073325)) (.fork (leaf 935920755438411884356153589818) (leaf 4497955)))) (.fork (.fork (leaf 58384761) (.fork (leaf 140204713140347) (leaf 4473315))) (.fork (.fork (leaf 4506001) (leaf 57729259741193)) (.fork (leaf 101716973494325) (leaf 593))))) (.fork (.fork (.fork (leaf 138003407855771) (.fork (leaf 4432411) (leaf 16079778123998781467))) (.fork (.fork (leaf 136905372803273) (leaf 665)) (.fork (leaf 35738356211759) (leaf 473846227747)))) (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 61026049810471)) (.fork (leaf 52883652708) (leaf 455456154355))) (.fork (.fork (leaf 35737953558581) (leaf 437603017411)) (.fork (leaf 68727329169461) (leaf 57449295)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106114751783085) (.fork (leaf 4243763) (leaf 123709622493385))) (.fork (.fork (leaf 69826572574767) (leaf 132507057627309)) (.fork (leaf 56531679) (leaf 792339658304644129070137081888)))) (.fork (.fork (leaf 4424161) (.fork (leaf 54532587) (leaf 138004481663099))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 55401045)) (.fork (leaf 615) (leaf 35736342732817))))) (.fork (.fork (.fork (leaf 114912724033613) (.fork (leaf 4309361) (leaf 1064700371365736244199323451438))) (.fork (.fork (leaf 35737416605737) (leaf 68726792233005)) (.fork (leaf 16516627844052246619) (leaf 1010224360840251973481320841240)))) (.fork (.fork (leaf 139100905971885) (.fork (leaf 124801482793059) (leaf 5014110))) (.fork (.fork (leaf 54303183) (leaf 4407759)) (.fork (leaf 58186665) (leaf 62129453998121)))))) (.fork (.fork (.fork (.fork (leaf 54494462076) (.fork (leaf 457066963705) (leaf 4456887))) (.fork (.fork (leaf 645) (leaf 53778831)) (.fork (leaf 29140078370853) (leaf 4506061)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 57645927) (leaf 68725718556749))) (.fork (.fork (leaf 569) (leaf 99509627953173)) (.fork (leaf 4497955) (leaf 4587977))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 464718308107) (leaf 54876693))) (.fork (.fork (leaf 4210987) (leaf 132505178546321)) (.fork (leaf 137997233119347) (leaf 48934106603603)))) (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 140204578857083)) (.fork (leaf 70926889607285) (leaf 124808194449539))) (.fork (.fork (leaf 55253571) (leaf 134702322458677)) (.fork (leaf 40669405231) (leaf 139103322218701))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35736342749201) (.fork (leaf 911196408632676376074215096368) (leaf 57088803))) (.fork (.fork (leaf 66526426865737) (leaf 123710025179351)) (.fork (leaf 67627146567723) (leaf 16408510665058967587)))) (.fork (.fork (leaf 56171187) (.fork (leaf 138001394393243) (leaf 69823350956063))) (.fork (.fork (leaf 443509318355) (leaf 1143928535060736335292688089166)) (.fork (leaf 136905775440087) (leaf 58006419))))) (.fork (.fork (.fork (leaf 107211175518211) (.fork (leaf 4555181) (leaf 4440573))) (.fork (.fork (leaf 4587989) (leaf 1084509830362490931464203714614)) (.fork (leaf 639) (leaf 140202833862815)))) (.fork (.fork (leaf 4342049) (.fork (leaf 1138976170883411369896697167948) (leaf 4530727))) (.fork (.fork (leaf 123705863954577) (leaf 40134925950983)) (.fork (leaf 136904298930377) (leaf 955748349207967563039883952259)))))) (.fork (.fork (.fork (.fork (leaf 16480616639220310139) (.fork (leaf 120407194820635) (leaf 45631544647683))) (.fork (.fork (leaf 46843117578) (leaf 4260161)) (.fork (leaf 4588001) (leaf 448073278175)))) (.fork (.fork (leaf 4276521) (.fork (leaf 114912724066449) (leaf 58384685))) (.fork (.fork (leaf 72022507970563) (leaf 130304007577645)) (.fork (leaf 4522491) (leaf 4358525))))) (.fork (.fork (.fork (leaf 51944013910) (.fork (leaf 629) (leaf 122608365592731))) (.fork (.fork (leaf 4456879) (leaf 4358529)) (.fork (leaf 16228362279233740827) (leaf 138004616012003)))) (.fork (.fork (.fork (leaf 4473241) (leaf 461765157637)) (.fork (leaf 124802288115811) (leaf 1188499817268446144018875940960))) (.fork (.fork (leaf 985462536780692576485103419406) (leaf 931005867666333555936184696888)) (.fork (leaf 58383297) (leaf 85214231765019)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15971660945005240323) (.fork (leaf 136905372803301) (leaf 55958169))) (.fork (.fork (leaf 653) (leaf 4456927)) (.fork (leaf 53942691) (leaf 56628003282983)))) (.fork (.fork (leaf 134705544077493) (.fork (leaf 99513654485013) (leaf 4596271))) (.fork (.fork (leaf 4571547) (leaf 56892171)) (.fork (leaf 129207851311203) (leaf 990414901474535384244131266576))))) (.fork (.fork (.fork (leaf 55056939) (.fork (leaf 95111044505643) (leaf 137996964552795))) (.fork (.fork (leaf 4391251) (leaf 4456953)) (.fork (leaf 1054795642494563965795006758954) (leaf 841863303177095435342177665044)))) (.fork (.fork (leaf 139105067163771) (.fork (leaf 95115071070253) (leaf 4325755))) (.fork (.fork (leaf 4596271) (leaf 61029942616163)) (.fork (leaf 4555235) (leaf 4571537)))))) (.fork (.fork (.fork (.fork (leaf 452368769771) (.fork (leaf 103915996749877) (leaf 123709890928845))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 4456943)) (.fork (leaf 85218258313243) (leaf 15935627749403353115)))) (.fork (.fork (leaf 56138415) (.fork (leaf 136901614280857) (leaf 671))) (.fork (.fork (leaf 69823350956087) (leaf 54122937)) (.fork (leaf 140204444672231) (leaf 473980461859))))) (.fork (.fork (.fork (leaf 4440493) (.fork (leaf 57731273269289) (leaf 455590388467))) (.fork (.fork (leaf 5218380) (leaf 123710025162911)) (.fork (leaf 53582199) (leaf 1138976170883411369896696709196)))) (.fork (.fork (.fork (leaf 4456945) (leaf 470758843163)) (.fork (leaf 40133315338247) (leaf 67626341195803))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 16476099295160590435)) (.fork (leaf 139104127393965) (leaf 125909315919971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46440415236) (.fork (leaf 792339655980340863884071403552) (leaf 4522465))) (.fork (.fork (leaf 4571535) (leaf 54680061)) (.fork (leaf 4301323) (leaf 58384669)))) (.fork (.fork (leaf 72018749874179) (.fork (leaf 97318390243373) (leaf 4407803))) (.fork (.fork (leaf 4309293) (leaf 4268551)) (.fork (leaf 56630151028807) (leaf 55433817))))) (.fork (.fork (.fork (leaf 41877512257) (.fork (leaf 435857973953) (leaf 122606218076311))) (.fork (.fork (leaf 57269049) (leaf 1064700371882249584611865968782)) (.fork (leaf 35737416605713) (leaf 812149115899509319876720771140)))) (.fork (.fork (leaf 4506089) (.fork (leaf 123709622067353) (leaf 56351433))) (.fork (.fork (leaf 5218911) (leaf 113811198828687)) (.fork (leaf 54335955) (leaf 4506063)))))) (.fork (.fork (.fork (.fork (leaf 476799378221) (.fork (leaf 70927023808625) (leaf 136904835915977))) (.fork (.fork (leaf 55827081) (leaf 43488321625)) (.fork (leaf 440690401997) (leaf 136905641074869)))) (.fork (.fork (leaf 123705863905425) (.fork (leaf 472369652513) (leaf 40134926016521))) (.fork (.fork (leaf 68725718491165) (leaf 38655893521)) (.fork (leaf 4538755) (leaf 132507191861423))))) (.fork (.fork (.fork (leaf 4489627) (.fork (leaf 48185458718) (leaf 54431396159491))) (.fork (.fork (leaf 55024167) (leaf 4571563)) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052)))) (.fork (.fork (.fork (leaf 125907840344261) (leaf 61029808365607)) (.fork (leaf 117110136316053) (leaf 452771472107))) (.fork (.fork (leaf 4424117) (leaf 4227441)) (.fork (leaf 467805692693) (leaf 8246941245443)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26941189365777) (.fork (leaf 62129722466349) (leaf 15935667331822084195))) (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 138001260044443)) (.fork (leaf 681) (leaf 96217938927759)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 475322802985) (leaf 4522493))) (.fork (.fork (leaf 4235779) (leaf 55777923)) (.fork (leaf 43085619283) (leaf 66524279119913))))) (.fork (.fork (.fork (leaf 54428711542787) (.fork (leaf 4424141) (leaf 69827109511255))) (.fork (.fork (leaf 138005152948451) (leaf 136903761928345)) (.fork (leaf 4440451) (leaf 4473289)))) (.fork (.fork (leaf 16223910910703919227) (.fork (leaf 56711925) (leaf 47245819920))) (.fork (.fork (leaf 4358465) (leaf 133606032564323)) (.fork (leaf 132505178579089) (leaf 137997098901611)))))) (.fork (.fork (.fork (.fork (leaf 72022508003331) (.fork (leaf 1158778375661147563935220793428) (leaf 70927023825007))) (.fork (.fork (leaf 66528037642343) (leaf 42414448713)) (.fork (leaf 66528306044981) (leaf 1228113899115955196763739390064)))) (.fork (.fork (leaf 757673105447744466510940487698) (.fork (leaf 16512158879041675419) (leaf 4571545))) (.fork (.fork (leaf 56498907) (leaf 4227345)) (.fork (leaf 140200551833775) (leaf 124802288148579))))) (.fork (.fork (.fork (leaf 133) (.fork (leaf 1188499817268455153417690808416) (leaf 54483429))) (.fork (.fork (leaf 114912858316945) (leaf 931005867666333557036501631032)) (.fork (leaf 478410187567) (leaf 70926889590897)))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 55990941)) (.fork (leaf 44025258081) (leaf 35738221977645))) (.fork (.fork (leaf 442032743119) (leaf 57826173)) (.fork (leaf 134702322573365) (leaf 134702322065461))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4424081) (leaf 451160662759))) (.fork (.fork (leaf 139105066262651) (leaf 4522489)) (.fork (leaf 58384765) (leaf 70925010083873)))) (.fork (.fork (leaf 64328208916533) (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051))) (.fork (.fork (leaf 97318524526737) (leaf 136904298930389)) (.fork (leaf 62129856700463) (leaf 463107498759))))) (.fork (.fork (.fork (leaf 4342033) (.fork (leaf 4456929) (leaf 4505999))) (.fork (.fork (leaf 58384657) (leaf 138004481400955)) (.fork (leaf 4243757) (leaf 1119166712108022117865006071876)))) (.fork (.fork (leaf 4440549) (.fork (leaf 55417431) (leaf 24740957921293))) (.fork (.fork (leaf 4555189) (leaf 41743278143)) (.fork (leaf 53188935) (leaf 4334095)))))) (.fork (.fork (.fork (.fork (leaf 87421577519247) (.fork (leaf 57252663) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 141304224751857) (leaf 26941055115281)) (.fork (leaf 950815326183454880137596502112) (leaf 120406925860891)))) (.fork (.fork (leaf 16512123694669062235) (.fork (leaf 1010224359954776731096469012504) (leaf 56335047))) (.fork (.fork (leaf 124801751228515) (leaf 5014111)) (.fork (leaf 54319569) (leaf 4456911))))) (.fork (.fork (.fork (leaf 62127843418185) (.fork (leaf 125906229502117) (leaf 476665144109))) (.fork (.fork (leaf 141304358985967) (leaf 54628696190)) (.fork (leaf 4456855) (leaf 55810695)))) (.fork (.fork (.fork (leaf 4473271) (leaf 43354087511)) (.fork (leaf 440556167885) (leaf 4538829))) (.fork (.fork (leaf 827006209981051255601953849358) (leaf 139104933028021)) (.fork (leaf 472235418401) (leaf 51132995575837))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 38521659407) (.fork (leaf 99513654517813) (leaf 4505987))) (.fork (.fork (leaf 140203907735759) (leaf 4407707)) (.fork (leaf 54893079) (leaf 132506252353681)))) (.fork (.fork (leaf 137997233119339) (.fork (leaf 1247918824308831417896466317432) (leaf 58384719))) (.fork (.fork (leaf 4243797) (leaf 140204578791547)) (.fork (leaf 70926889607277) (leaf 124808731320451))))) (.fork (.fork (.fork (leaf 128108474425541) (.fork (leaf 452637237995) (leaf 134702322327605))) (.fork (.fork (leaf 4972590) (leaf 911196409186092210184164016176)) (.fork (leaf 467671458581) (leaf 131404458745903)))) (.fork (.fork (leaf 141304358969585) (.fork (leaf 26941189365801) (leaf 62129722662957))) (.fork (.fork (leaf 16404006515675783203) (leaf 460154348287)) (.fork (leaf 54155709) (leaf 1143923699357457876775989264462)))))) (.fork (.fork (.fork (.fork (leaf 62127843434569) (.fork (leaf 136905775440055) (leaf 4465183))) (.fork (.fork (leaf 945862961526514563876414799934) (leaf 66527500738633)) (.fork (leaf 53689057392) (leaf 455858856691)))) (.fork (.fork (leaf 43433863553039) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169))) (.fork (.fork (leaf 66524816023605) (leaf 1138976170883411369896697168012)) (.fork (leaf 4555249) (leaf 123709622395033))))) (.fork (.fork (.fork (leaf 4407683) (.fork (leaf 4342045) (leaf 4424137))) (.fork (.fork (leaf 16476112489837125755) (leaf 56695539)) (.fork (leaf 4292929) (leaf 127008962797667)))) (.fork (.fork (.fork (leaf 54712833) (leaf 4309289)) (.fork (leaf 132506252353741) (leaf 137997233135739))) (.fork (.fork (leaf 72019286777859) (leaf 4555259)) (.fork (leaf 4391293) (leaf 100615985504407))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92919001391241) (.fork (leaf 67627683438643) (leaf 1025081454921766890906921844766))) (.fork (.fork (leaf 141303956250849) (leaf 16223858129850556443)) (.fork (leaf 138004750229731) (leaf 4522393)))) (.fork (.fork (leaf 124801482776643) (.fork (leaf 1188499817268455151218130681952) (leaf 123709085573325))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 478275953455)) (.fork (leaf 140204578824415) (leaf 70927023743041))))) (.fork (.fork (.fork (leaf 85214097530899) (.fork (leaf 132506789388489) (leaf 55974555))) (.fork (.fork (leaf 101717107974297) (leaf 43891023967)) (.fork (leaf 57809787) (leaf 39058595863)))) (.fork (.fork (leaf 762606125262424593148619816980) (.fork (leaf 881482221023039860632889884708) (leaf 133605898084451))) (.fork (.fork (leaf 451026428647) (leaf 4473337)) (.fork (leaf 58384753) (leaf 841863304062557166928214507588)))))) (.fork (.fork (.fork (.fork (leaf 139105067032699) (.fork (leaf 124807791796355) (leaf 65427989127267))) (.fork (.fork (leaf 50064736314) (leaf 55237185)) (.fork (leaf 40266702889) (leaf 52642485)))) (.fork (.fork (leaf 911196409186092210183895384112) (.fork (leaf 112705378295821) (leaf 57072417))) (.fork (.fork (leaf 131403384938543) (leaf 56154801)) (.fork (leaf 45099130993) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 62127843434573) (.fork (leaf 57990033) (leaf 4489645))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 61027123585067)) (.fork (leaf 4522453) (leaf 66528037642341)))) (.fork (.fork (.fork (leaf 53286355050) (leaf 55630449)) (.fork (leaf 1138976170440675999679115264076) (leaf 4489713))) (.fork (.fork (leaf 123705863954585) (leaf 67626072694811)) (.fork (leaf 119311307448473) (leaf 4243741)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127008827564131) (.fork (leaf 4538849) (leaf 447939044063))) (.fork (.fork (leaf 4227369) (leaf 123709085556937)) (.fork (leaf 4325753) (leaf 72019286745091)))) (.fork (.fork (leaf 4440571) (.fork (leaf 4358445) (leaf 4555237))) (.fork (.fork (leaf 625) (leaf 130306155323469)) (.fork (leaf 105014032031887) (leaf 141304224686305))))) (.fork (.fork (.fork (leaf 62126769446957) (.fork (leaf 4424089) (leaf 461630923525))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 985462537371051437238592258062)) (.fork (leaf 4538831) (leaf 58219437)))) (.fork (.fork (leaf 140204578889967) (.fork (leaf 96211495673871) (leaf 457335431929))) (.fork (.fork (leaf 4571575) (leaf 649)) (.fork (leaf 30239724216359) (leaf 827006209981051255601953849414)))))) (.fork (.fork (.fork (.fork (leaf 139104664461493) (.fork (leaf 577) (leaf 99509359386645))) (.fork (.fork (leaf 141303956119769) (leaf 4563499)) (.fork (leaf 4522395) (leaf 56875785)))) (.fork (.fork (leaf 46734412161093) (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888))) (.fork (.fork (leaf 55040553) (leaf 137996964618331)) (.fork (leaf 1247920940039705221737177874552) (leaf 72018481422339))))) (.fork (.fork (.fork (leaf 138005018534011) (.fork (leaf 97318389293101) (leaf 4260209))) (.fork (.fork (leaf 88521357615247) (leaf 141304358904033)) (.fork (leaf 62125695688749) (leaf 1010224360840251973481320742936)))) (.fork (.fork (.fork (leaf 4366867) (leaf 46173003905)) (.fork (leaf 113810124972175) (leaf 443777786579))) (.fork (.fork (leaf 124806046703747) (leaf 58039191)) (.fork (leaf 4268551) (leaf 4555261))))))) (.fork (.fork (.fork (.fork (.fork (leaf 643) (.fork (leaf 53762445) (leaf 54429248413699))) (.fork (.fork (leaf 4440525) (leaf 138005287166179)) (.fork (leaf 57629541) (leaf 4506057)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 464584073995) (leaf 47380054034))) (.fork (.fork (leaf 4374849) (leaf 125909316690019)) (.fork (leaf 54843921) (leaf 737863646672391243276268879882))))) (.fork (.fork (.fork (leaf 132506252353737) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522))) (.fork (.fork (leaf 58384705) (leaf 130304812884013)) (.fork (leaf 1158785629363652716749034913876) (leaf 62129454243913)))) (.fork (.fork (leaf 633) (.fork (leaf 437468783299) (leaf 66528305913909))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 57432909)) (.fork (leaf 99517815234611) (leaf 51129505521691)))))) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 62129856897071) (leaf 16408563441617887363))) (.fork (.fork (leaf 132507057823917) (leaf 56515293)) (.fork (leaf 4260113) (leaf 140200551833759)))) (.fork (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 54499815) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 7129) (leaf 1262776220732490710621275799678)) (.fork (leaf 85218258296859) (leaf 657))))) (.fork (.fork (.fork (leaf 33538661785629) (.fork (leaf 53975463) (leaf 473711993635))) (.fork (.fork (leaf 44535120011273) (leaf 103916265447477)) (.fork (leaf 138003542139035) (leaf 112705378295877)))) (.fork (.fork (.fork (leaf 56924943) (leaf 49259331630)) (.fork (leaf 4407779) (leaf 4456849))) (.fork (.fork (leaf 95115071037483) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (leaf 4555257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [185757470720,120139825651574157971477,984185451792022408108281879,120139825651606370488345,8151543455024211180292771895,35850991769249508771168806416380839256494157,955101107435453978611800,3961659608259595000986059673690,958347734392426859696219,1611688953327247546187051329411645689663584,7965368878803558296246390883,14383355602767972,35857698389021022784435667050666800481144937,127596536630518583408,116292382422731106390129,8451416384296620163979120756,8448998237527640862274719862,8448998237509485726276882551,8451416384296690532723298425,559878120757257931113495510918467737,147384471722,109803245739,8212023098997335974059544756,8151540208397254207411687605,3822993396831870252159535780022,4476666848432088471460022194359,36775956664,38386766009,38923702458,40534511803,43219194044,45366939837,49125494974,51273240767,51810177216,52884050113,53957923010,55568732355,56105668804,56642605253,57179541702,57716478151,58253414600,59327287497,59864223946,60401160395,62548906188,64159715533,64696651982,66844397775,68992143568,170744811729,1895449268434,1901354979539,1907260625108,127989809984170758358,15624128417435873,15575371702440162,1038482444534174224814309,8451416384314775299976958209,303476245283290184458277126,14334971185565962,1761687081229,65232436786385990002377797505298,122688147732,146312696085,170726461718,305741993610885359085577106872766697751,150605435160,123761889562,145238757659,133428187421,146312433950,86238722273439383881367815941645631050595296612647,37322139533397152902651340084777260,11285402223239670384301947193794464793963794736,1480962035233627780052457233161561256857907,149533659444,118260847290719539511,121467608145554379069,117432083801528930636,300707184747099824067871488609672738883927904591,534326899599188483818842233147330896,121503834853592469842,244597424051107799771622916636940865876,252573684006177816238196290913606439253,8153984033592630577723019608,125910552922,8560440773122258826367439199,106551312390378831843680,148461097313,146850484578,1840079802724,959924146214113622600290662,4419695743743660128298603698206963503464,4448938759650928277502487453533131084138,4463560267604562352104429331196214874475,3644632100508856551023087980908,15324652449206646,15271869448294775,1797660381562,1803565961595,133426549117,15320253865824638,1031704150026294503215489,145237709189,1798198038919,311057201673539447808240220712296157582,150605697423,148997968280,126769088193474859418,8262800935296622349122802077,133427401118,1846523040159,1852427899297,121503641340619854242,1834710438307,306806014093868873628156406454549713856738529705,15478992077164972,1028742545615871454319023,1022249291701925692150193,15223485031092658,1786386158003,14682447462109621,8451718616184010128357429687,337644682622688423273093138116352283064,121467801659600867769,15474204284391866,15421421283807675,148459786689,123125328636371276226,145776218563,15131114779873732,69235813989854400959545846600134,119089606531404501447,126764729727234609608,38682501290526603175637321275183071092642254,4721985020816235739213540194724495856082,730416145139295392617681729139864373028979547398476243,147924619732,70581075013579181215741166588375,70581075010332554258768285503960,1051739546661867618931164,8480437402727610269727560157,567179788214572678761046820105851365,147386044902,3693336544184603112,1051739511868956834992618,68798139404467632182838824669679,15025548778312176,15175076990783985,15570967213478387,576414167305527414603870466802520568,576414167304315092601760240004043259,8536047980341835442569941502,144702476799]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 68368118976601314809689674042874519033661596444918712638766492414230067215612132007980588441417499025848670126748663847457396390215585794484101845623909523726630518984309074097186238398704914500290488294134396433903904131519167373435825766005008279790105754678435065658629654361900018740425462544467224788642874356838721312451956890714942603043186897893924217190427095457452844399042038618358919850884527529087919975903642115555955112178792496117399206739967936745174194082855162575492364539644961443999810366326930846570481139981952745607657062063141732420741410153080882162819488649254295972982946219049602318962368279628847685113550459804305110637132715609747655678140969521077738030843926748168240657825012556527775658439133514320514418277644570505195117075614027518572241148605031788242176691493720202938635018599088396880863732071758414020344673983630951740166268756581794478172336776331082475184099054442810679253623569076722619653789906207593743677578620076990603055132312062627204999086373366099309244480978192665732195322817391109233189832688244077364665773832207917108070125197709432297244465680137173322235074387833661201423445528002959753209530207749804266112139795790286456838874387229203263219551493601878169020419236100047450932320444301985404560286335013604749724011018967544662710639343839837649850368784086677290254853310172959716035743119984776667718945658416279447765577449585866053369581034195047545322125833205396979980277589405590578839933915535515476667793701652839970384670364025297222648265872884661486388381661913419348788778820876312977017444761775451727285474570205777504595091953282372810246626081393128298702886308171914657414924655322878353838614274412990697432010808811714749362239549618667158903579700546621452683536899955489381163940196765629047841745013231763819835623282521597298027968386184108376515426319932522648174757646451015731546221065711239541148614824729097691521459845340215342862903185737061426511640013478602861572760056295894819325446158433173249794091055785864879494398483170683086199536179085412909371199019274870343180702536016411740564390574231555896740885576842974978378625571875960741494654566469687877646659030548798580902163710075840615418295548829264111126946299620209978926576181564001921093405861609288623996140744902820224099598691512270286798036711716482941756699578309841210471582551283498437109259399356423563790034392434454329575022784032599845396378539692047571619345738747382384224098641911260150778590044429305729953436959128007806271263757706104861203772489283904245202732324325599769881562207696960375033732127755024777437819008550764977503681181080796172258576521436779036986659729066582853928206132435730558763674027723919423865685390923524263399515141014100958262583813098489936313303985237784428137296758373497370612468522457188037125997945831575577825866948755906335090545755036650288906418227901811308033432684584287961267661300704760108094389787875914867575391876553340909713488084085053413674202093864874941409586872319599699743077463967562918347654348890168326212872318486682900120887765881753356929242894208122510162788603842065731343454198393749836867214501647674053311705920960088702456063000654108740482070246134740755565670673261158708346282072559572526976606057586893689635316033643715344314313065387182389629366135513434840047936506542560440492338391209150211661350280237481939296203836190598453058204463678469308454)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [129132630528,14928779943711248,122296565148254540305,127161046494980149779,1051739115552189626389012,129132433943,8398524109233535368553402904,8345329897430965788102201881,126372767029025149466,36337200773231702653907179674311364536537627,36576764876456026471848887013171570478780956,305740289611161949215212099532488086046,38682441475266792854423040603865357403099688,128386126751916298811,8451413137669663191098036816,1041729071504341245629031,121503834854666343017,126764681347112178282,123918058929422537324,124314230557874655853,8451413137669733559842214510,127161042247548441199,3367337155829698736964179202672,68800059097207241285037682954866,90989004122520579011160741663113041916900956967539,69235813985132034476676201386626,20402606726,8533844405090736984523903623,1870148244104,41945271053836209382297112546185866,15122317612913291,69235813985132070505473220350605,271180767299596173564473761249782141583,70581075010332608579074835452563,225985960004830868458990729612585734807,20589403074207529472151292857833917951619998830137348760,15623750214062750,145237971622,35536663516926800410117125085893288,69235813991036703948119510979252,4736615763168766612058005986942802563767,4692738435204877347167925724912848835256,38052217102712429733446032191787705,14730843690865338,135576195771,141476008636,69235815202176403069772645077694,69235818830280045900932190638785,549169008486529847832570688017601228,147387617997,14590089022247630,43893531317140859200334999466349264,337644682622688421649509443652269511379,303951522894904418071658443097244997797359456987,303082401606292808860307489078749958877,15623756119839454,129132827359,679528484558416112003433817416777509577858674813735652,82949852973047826185738552011429001487106198213350,329669233399475295934678516137870136042,244597423456874819511909412645270721259,334986226591506927531424716490396046061,46710264558,285804708894783799800961611401312801520,285804709538530755002259443106014761715,148457951988,115708826357,14827588903342845,127596536656289436418,249914985150582943811691784691282252548,35861911382346058989586759389410328787915531,36696154141114215158409421488903526541267724,38050785728366271037101402263578884733768471,300704130372574341724223441359196431332461875993,1038482426519775446143772,8449219597717706340391818017,536274031418560285450951631487210279,24015571421208787734643801228251947,118657212436439765805,1798197318446,1785849221935,1051739561584473791107888,301819652241779611036573086726936753138586194754,576495316749756603471949587488772931,4646336825053666954309271387596708221764,116157129663065461575,1864239780683,8451390411280832438460289882,86238410063006605020779118165563396086674875618141,64578777929998067599364373713760,94535470996944893688172662026522354586398214559959504111215709244625775,305741993452410899726924217510437196656,37484250259842012524943799266415477,1845984662394,1038482372476579113145211,196739374185455023465907422772568724352,1845986104193,2463369306447898536874749225333884751522674589668228,301819674035807022539834598100551240577794020240,1857798706065,52808834093200624366419755806524243082579174934985498117978242291659346934323319735,4646337149810027201786572243487014622136,2520759694936013013506921381439989461041219874362303,178010177478189112635427712836684902443851685947356954185193880483086517813167239989691007899062405430507327938870745900097425556549671377626103845887]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 494786278579578939737491503661505634172782622063052520113998610888290586616816107818420743097625700486961020843772304541306381496938245115459818375236246510437077059726099803516737741658486092549877330404224769884417616428810187257097317332507915684330378953929891502434388033387672535898829632382451117954952334994453507903443767369921595513315640799042574887576892708899626582652002183671885519611930310802200750963617203921840779724310866923941700717820017081487371686546131547734932585296880290749934987078296911996592285749973618745117828376881880825866961448819204094064435945292217288939239290777117895421521373220212948921530573822479044104287506126870147487256375959900451985851688449273356946394795694555270257828994521470228487771346165692364809618494809162487471528808096981981842834174193216327476556671931210772002513117365125915182204519803724312697590562456337371701733120410518182267142378261175664360515482590338826619495817537893644080071956726159375681513876022027303930026798333670462049124448026571282797228989412107507162971920173360142773804875705918940115720658829336257404522238879180325372960549085188295258521010460522914927212819849969246553826449959761057986849480715875555190809070118161268428664814578290146533692660870274726120831298721584444871965312223193017587896538330870477828010745945906530683357524357480110449007074780848372558345543809339380088719475110615707258779822041407960397330031879662769500715558353216694370183248059432820385017193930061255913145287180769570839577006700581900491355392628212255082889299869380587121509983596435905365868353903085570208517776749293738305480978568438426044639512711939337743128258959732495575515516463881073937080213391839969432967838124661552820150894182812807484767315191639043261832523202907304883130057208679471926940105259135823513673272268758075527930030977276736263068201413939338221685880685971603024678512641364747185041462616269863053349989733749026263772691149921514121195362573067017907582026967792703902131301508994246337745059075139586029863719389959981874727141494075488809230325100917429550110157465251121365481843979845031306072531513743593075030309742023223624973116883816352753477131937454971588553135045939457039425066892298489408088785001601331442150277448434903486782323530144641019925566669367201451410864795447944673811901078689790093517051533868292909890802823914258557822048922267941421948165160961984331279126588780481643379758192754031630411884312332433718202170658330908369891215803996916290305106192860325117694312570423013306443827496930770611351080731630003415407608593830854255667854118007421442968746782150171223315147653580040525328360558676256928920476887350753849071198091243812268443430519253438366008157001028917301675550023404907072291459796861156775949587883514911339382718840990970902751088365810561729100833060954253586917081301440834348880505016923399567709350386995355233134355332831871491031672904211089510401385670670115394389024046075985595251187705329227060438538608580004701097082274984184766318650680109760016851731991166616686491436860517675674218512368832921457277682985519593063250479599707506076386204810105956272387359473932388559752089)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [271180767448148981820602349381258843190,38332820804573445285307249616388489534953961285355380456618553023291927998686244752988135915296307131156715902009,140938351674,42269611266746657269405941041075260,2852329912262680086762054227007,271180036934751020713509114522490377281,244597423456874819511891398246761239618,1031694024579704590013509,133425566790,300707315805657219689894037118908076709269050439,36843219267795362675362925625846749343093847,87698662417539290579647238662725874018695396103262,35977519652940279128194646906641864976340064,30506011840789485154589468643824739,3803107770711970567280909096039,8451637450077511537241461867,14836409692427372,2504638410930206115896554092240310257161328,35977503702204329709204172060957141612205172,7879800040531506121725285496,4991683760158820886944415487097,95142064855619948178544925005557724947946181386413689691275636873729186,300704310041664075979732150020989155306077525155,64551321932034098157970662724776,128386078372599272618,8156659550091542019687158967,37186160749480366545796680923605272765764795,37305940142636536884935788785421255176197308,37425719535792707224074896647237237586629821,37545498928948877563214004509053219997062334,15276268031677634,8318655609919902329097786571,14735224557114577,5358039045545741793034449818836,124314375698778887383,147385455832,559878120757249813249022404493907170,305741993333568655955527711118776997091,302756109268357790949123406037922058363620922610,4338039321449963725856814863603,3961699507091521129016755229942,4337971620718603565688125330679,4393114347893763500815396737170773480700,274454940333379726998607107,148459984135,123918058931033347343,69180182170345498040425829167857637329941439970979945331582647382595630848976130804529966244673197374,15543226270400883356054631669313390272984706708564611472328199999436932267230946760000,4912455596463784758257938601281,303467979844908465599124806,69235813991036703948121926899015,20179945107822791441250366463852406020799413575670142280,8451637449356935600889206089,38682441475266792854423040459743572257477962,2931588308253025844315112641868,29857420400348812579478538015905101,27585869709377320450984302746441040,30506536735829361033118351235913041,40891873363221060489675868710016339,37970849813664483375029323816408404,36997363477330665144080504037938517,24015403004543931401038843736167766,25962752096817538778953089885312344,25962742118342495460176383590798681,3961659608259324778411347678555,321692972949234104031969997296585807196,3307908780684086572792720856413,3307908780684086572792722691422,2693854246634682870958395888992,236621000826574076888484617188686304609,3644650234838908665829292250466,3248480404358026903089244673379,3644650234838872628229737813348,3644650234838908665822849799525,3723878398533908756916214699366,3723869935610413541557664486759,4991683760158784831759117456744,3723878398533908756920509666665,4516285765982939033117445461354,4516266421989107470946063881579,4516285765982939033116906624364,4654951975344502349295367427437,4753961791930654664802058638702,4753999269073784576075503768943,4753999269073820604872522732912,4753999269073820613670763238769,4635142517454610866992379991410,4991675297235325671585865274739,4833208089955706870690890388853,3961659608259595000986596676982,3961659605898141536976525071735,4575694797429831507103957063032,4575714140242945341170752361849,4575714142308998702820923479418,4753999269073820613668615755131,4753999269073820613670764811644,4912455596463820787054957565309,4912455596463820795857494087038,4912455596463820795851050587519,3367337155829644687171580990848,27585315112239720600590357585597825,11107018054345552226680508951688139331301643652,10527187777519456040206032219439163946605876613,82950254462697279297294167165133973337140950111622,1377612576079061326208733788304988378174855,10125714474249002219938788087332641783094023560,10883961594388411895531333902915021234911188362,1367954215628293306848358864592994739488123484989822355,14735242274248084,1762224018837,1774036620694,1810011362711,1810548299160,1834173502873,1881960846746,1894310385051,5486784809631421341623958738332,44785719597174923942692205560665501,44461201043516497215909049540089246,44947978874004137306083783570953631,44461379309302662587322272380753312,43812421430149504133847051557016993,44786076203709068153779755927016866,45435113311025921607346067968169379,44461557650050641426996599906440612,4736716620114328340358944851130610750885,352258076017783333585737262795894166950,578212002633638396551788109022762407,42837697076396882880950791602771368,38803245693227757678421519636638503999542697,2918428407213271075427887035313955492238762,5397653126802873961831221794220,44217812128272677170821682524657070,44217990394058842542234905365321136,44218168734806821381909232891008434,528804429274476887153904025895802293,7883151592712914041070687672,139866052025,346276550036751212157670131024632616379,2836760639152245844196677129530331121489341,42269690494910352269497032258491839,343625801717446971383782336996761867713,145239283138,359574185521410097615783656898723419588,43893650181148394655126076870432198,359576944572955039761373216648038553032,150606681545,150605370826,5556109451831402637018309694924,45515886342906384077954306606962126,142549751247,142551324112,142551848401,2891205817859595998350817066719414035322323,43080907650892724086363831092516309,144160363990,356910374003030539140900587506875373016,5437267208060006130627993769434,44542568424457712653901311507502556,148459918813,148457887198,148458935775,148460836320,5476881289317138299424765744610,44867027501375695995801217406473700,148998231525,45029286778204909359192795416761831,45029346254945352744076045538366953,45029465118952888198867122942449131,142012093932,142014453229,42918648374063510722972253082228207,126332283006326478320,69235813992955435547764557420019,2496253717708709411391780097067308848519851387491829,124314472455802131958,127989809983096886775,8615846824533484254498002424,118693294010553800185,119053577582696928763,123125280256248845821,549011800643378623391201788525909503]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 118623453885189885251653811089345541492370748111350688934142389968832893827331164648335959621929253264857965031072364970765186461341112855356532337360978736689769371222980103362751901524472831239661745411800690745890762423033835568388088137779140302620642625863322224333623807830303686291412569507838134167231004016829472143782867821152805784552894322717226462736113633385418383973882057693104262247818052755169445078778315061285647243993917767867823014642073874791695099604689068482069675604275758052505435040433139437964934736766145702709915430041200891293563404367217558659942273524416524239785445604118718260783732651651119341969789315047269707572208448824963950125980307808638501382512245737245358532731640518644730325142952336148844391539424051575065512165941608954780221914209856566383814819827179349613584466085868006422539124379480508943092847601954876857887361065428137115415961698627981900074278762131108579914996477128005104840953616279336616835443384702669126603021552763225556364759886669010004317363910593736837839328798297396920807921873943183445605894121718064215847814279197008034733166135834266733694252816153685930913384813353206194458226819660734652398598778030250586772483845067758464674114566823477410621307883054470581149608073189289531798461531559312606408087214463190462873849341943677593585792915408296607639162453388945040575580280165417183386293375560505834331445223629465713869789439285145217654857485832424277337994116969481685203466296124694240214980442309842525464389423937609018523598934774288481884930389691783111305886240541753811651277922315378769910695587373925275815587804589413078131598075891982786796134322103185076015075503890208160256213885426218402193206376788710221640580966119700835983740636178829918566680968996484386804484362906509771442247245764952163223018837092250575841317088677725196029043886051253523846657353246681101631565482520379429748334539520138379670364788228218431264028718385822869625030620324316101981663763833448702546284109377490820841194242524366730074900160910664010089354032900337337868040174508027676183876729081295207594796514743863270230481782234573978184280891453016695583233798362697689754804602392098440529067111266304681113417832148237894983654302480232053613909440841388957463885672842531932011361870571442056380961822457607827451302707641644773354756886607764471464304562617405940485553611269190956290077477099457182950195416832213444346007325829322154473518648017142617417004731727585062732790527774617796451512930851339210791226458706031370993929720777897624515395490821445592230597128222500783484798533873578792313113854778742828899916413123192221478422413291544159335026859424365158921541585625357095320201001323075554100287234020280545112971066256166874081282094632904384975968759944167739947273842893985927843363756099536447396188215999923018168298508029461557310487854175607626052295856556485772077849590452053174182659658363328568523943197278988451094852223952655209092727209310351019178513100325831201985536607601157954707442395495461005420411155842594565573084958211444601091674462133424554818891708237314887760398075358260422932750190384954147324882569648998156809497831487781940149149503372048764297195649120713953906992345484532981586174493013952855611464310252058551125090960491967014110793659187390547346721495322929333471485274739387587236937926068127939028508077620578169809234099929808643286021106085855929725355965063227010636782319728468878398380786194993310879447277080841787472029654616006983415867640441429552318220377751688564322996031186135253794161884)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [36843219267795729181776880734129774940722689,2512330503328291725859498328656692677231942775707139,554523564621893003380777224298436101,2512330770937234108226976027086197392727818905949703,124710789224084608522,125539504332078913036,169727598728043228418846685324020753681947217793717006079504,125539552713275217426,4586521565253371375722615702271308928533,127125013299914675735,127989761602974455320,118296880485785015836,119053577583770801694,119089610778836276768,120710959421247788577,7991968198422224904444122659,298652527148523973215387140245821236191294494245,120674974607915554343,120711007802981029417,543652193074331871110774166021543467,20179921359580829014901583879822894163418195331060438573,36472992052585609469737219363277668569781809,2967424424514961720574726897470906058249780,2989202495997901782236382872346539223782967,3021869603222311874728866834659988972082746,4476666850645913939685159310908,3941850147122770305940413683264,3941850149484205748954369037889,40080557174451183692190109838808643,25962128096456232452716146101065285,25962752021863695240988312292726343,25962752021863695186934120842270281,25962752021862809743218582783792715,38782482959815115313539482408293965,1611646414137130074417645222943598145803855,4021087984585618641893055469136,4912454387537766925862673225298,3005544026357473576047363135114132470994516,3049100169323353699370675084865398802060886,2940209811908653391062395210487232974394968,348271771372936963457483504523099313754,38803229741518084215638617454737763683702364,2967432401262328468139465179081774431311455,346278578495595070196581451335937365602,343619473387689757902320179812118107749,3021877579969678622293605116270857345144424,180781498441604953619684714247310382697,29856826167367814509814035403675243,212681753306747125441132805437084669550,271180767448147772599634829572731311727,7991961705168306560635377267,294816913309251991470366720397604463019311601268,27720473550906207704200304079944026212137223839115783402573304794204706434,2447661063330048512720323292452462393105862191322756,69909253375505328485190044751501,8533844406189608695457748623,8262774666142148477591557777,413067244629244281613741393038697098207192046178864729925762520727,576495772311708179106422151288788632,69691375927705657841269740213913,1363652269184005186959063292087100781555159748070648618195981982,35977477782177193123574774912482782891579040,37970938956228087074861534895806115,1051738321682768973371051,38802234160703069720050854289918312078743224,314843668570594936916512836485870082025596556991,20712726763467245969781853639549731788144374964346263238,8478009210553279853588747977,2554350861391875654152300898329884454935702467024591,7879800040531506121725286096,121467608145554380497,8337787474496935696628675268062575897940900974667487090388,8615847119681389467405227735,291121621600943313329662244648699139802,32453915548341664379848678221158107,68344497162750221343874805241566,38803229740869007490613434010052008860882655,23684758059905810418489893410295223799673427680,29856974733472189069246165476153059,317876058045839865010221306329915910777189340900,304718574845828485785578549245915114176147199717,308643162995478674908642844138176072773156312808,565232676908339335781865885956937476,2463367968397736125478385408819862469472724296242951,36711272118320581806446543124420628863620879,7965365632212632336587396883,1051739150345117590460181,8534839054684247048303482650,65252272841234244674155075639068,4379005904080484620377037738366309275421,7989543853420790799844022047,4736713131391332170481079675160967386912,536331471165347983835383558224058146,1381570501185185723731062575273387542053867636774330708833441573,70580908382810644895949970020137,20718694437262579524004765743563422104604493968555743024,4722649634814009722271933780220228704050,40242836246231324307301269732038451,559878120758468183801602772959041337,32535322462355480378041288624576314,49622233985266865325241812756156482886075606068312833592672450339279408990357919554,1393962083591657975272665940582864705296196,2414425013565033606670995373396831578019288123021125,359576782283967649014792691971842217799,38944752140167004341403877785999177,212686864563100137711684613937781184330,90302867973502658497395399657188888725455703212713522739592416609081166,559878120776602071095822210579633999,38944762012252738395109119047931729,8424816769656296485252339538,8478009210553350222332925781,20712726762441411690649444975039088747602550335071164250,29856974723800044138097053927774044,93319692922339490690746725733816597626468087402123891776949878127695711,6261846796260381300848203677204008350761544537439977620496204288624373404899173,529029348126754341461529853692057446,528966688551307135570590763212445543,2504638410930255651633488937574980466612075,120674877847670691692,124710547331526498158,124710498953014876015,766340221607835545585900110838484698430331395510212465,1041729107541934894618482,317876188754146576198660106424641994829503829875,25962752021862366913267822138201973,7965372125466544049503442806,1048517509358860717889399,69909257002875335211928843458425,2415424210763712664900197061250953437433021700609915,19784839833922954950223866040240825087291728448427497343,576495772315336434556851234006439808,8507248038050211569595914115,25962752021862809743211984640284548,38803245693227757678421519348375142498998150,8507248038050141200851736456,38803245693227757678420338756772017273739145,38803245693227757678420338630653635521320842,4912454387537766925862133176203,1480962033854423930632692080680104357894029,1051739150345126180394895,787004677630720081713821830563431337640491497252820618487661394732358145950,37484279947431151083997409745246111,547204633116058475632694759063918500,567244099596145945448374876422084517,4453450136612995029384771862193160886184,124710595710038120362,424462755975131125064963693867535356859413701148148545760845886032307220462415078725571,3477198896948274176532182580162849643401296505865432071344868052957684851673640302855559108,334986226591490000208190409502608758725,14603204351567769301042785632778154668910060625373260812366145257477968066864593320280377674177343295428561,2504629105766209310339425597183171434551251,2504629105766209310339425597183171434551253,69909257002873137187027163322326,8533844848983537250784548823,8377999079761992741817951518880929197508682497960945557582332231079186641484786514879301422258149,19721992341941900602135886924655322919983420503027193830,129132566503,2604337348567827428574917052485071349235388896385003,317875807621280274473383282847491917785927817199,36997363477330665144080502691764210,5566682377532990787307455556938287473746777175612681656310,29039331808042820783497742325077512354253140975132741672287771813409666319833985891799367292927]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 609792733043149886184555473211968777051261540700372933966749007030400002759842021107785162080529335028984470408399321470193752395030439589224547794054114241404836798263245878758203330621202955850958090678178862833421736440041453885257557495261684963082994710810138666491461933777733011323496423527361510921193617666401348914958066260472955934517810862223568656821713329602502275818104558008370233580877217252462378247803338516268847907455999036086004321421548423518571645639072216493935954091938782786067026239262916330455302221456284458472134495079736079669492933483329377195939148723555789722348021609239801511220638352286230180045102157521619238957051289163461462795433909755285340811067825555700398886618959422588623077577071657026114206876958179685674149360981942909194717302437139450558855880235807358067641097651841613007719396035320505733134093552698454444877432625583483141318859722080814910604155489623422233177202862738277080690479202577038013321507298073928868296364937448226995504199701897643573314319974496810013131857323030384124498976094666998241517278291620869066934229010133207500273636353600436667089597126267425334277589415982352304563430343920351915886183444066384925845381864814425686080680731052413900535069930326398638919819961182250656249557354212700918195869471922068240155965508400612091786476482649665743846952406231875822362188073864917447205829125771962114204887549233730115153175880008489430244137192066172515562019152328460786998840514247618497934144475888029050132904544084157941637124325372194272775150990947697195094561893795582368602398942519353223029579714155773425419435560236352762926040833886484050491699831456545445981594325429012869424708890415219506044017522999394470383072588184534678003583236008460306064451817560589606368584305105563344681745926731356730368026609107299253768409155218320681736006952869949191843479908793084012413229098850841134737742841921132021547966789003791855049948171778982353567280969310445392682128310502706378751240512994224925334608644283397285866436471122610941031836404680813321550436266521053746916419570234071170417849411994063746649040396781432142191961293240138603739800657616146978685157331278301429752473515314440907383751268229833361071730809324163023333538072214330488735973659632880161919767107137994985164523226635456459645390528112182287742717108941612543872380249504364448640927602415434018837341393647645864995773482445839597071516818184345052414065450289115446381976400436384431038998533237769226995228808210966963505311076415976053103518161284897245371455087073821109173672686447240843014214816630262716696466367231504221941326823395019815425106682279598978320632410345510589809841606168229157481999316372147904424506869971505130158136386515470199479528527102208848439278401325731239946917959326793390801058051798603887789696130338878546663088614314643242658964946322809478224091325524888782418262983548522460303769537204576470086944609270906828456472997905412538065319593426388496454846012226128122792269969473245707033915767928220621084837695570673105390688440539523055904382798711310222945389901131625721074910313388229186878515158701218277593305135100145170321528671465580313286908225993943006377472740832198390855933011947640156325799133631013772991161471893029616452198667218883178482250601024555938405819821275071810070630399998558719640619168387392733505)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [5496763295006520285603437221893,1354808666516445528244534307616977230412156633074309179442829322,2627260818308314090530663651909749801173137629747860594631226110885563487559421760399763660104549094425265751074524412119827676638844633061421,6448026649265325308282228921886284998166685634707795856570892174947941970188337,8369173125208409307160057921,68560266232999867395110442211395,21268923138627950267276329494016416511377334763762227272,1309861528508219086112880831505665932816460311896257952636573822,8776606115270801457024193418030465004447515737070153580199785954643322386998034641551999128646537007364814903714093193,4736716620045032713559460121333972998314,329669314529093158654852810641228863662,4585639426092480403277681793199,305741993521735540893473452034923829471,307071221517524085315119916800511416546,4676909231394400458063415810722967361764,11390232968804487957414745905027670568011229308898974595520879761642,4677450348870318467740678905837886707948,4605853704487807219401026215235282754056501356855420326572604487738709507606385961387465312721146172491798765,308768000409546273543840592496211931698878585073,4646337149809901472025286522787135920370,11391564116916058644061437295089120908917456887754643673048764487924,4692071856823952525224060317288225380605,4565832383102406774290836887806,4451600379708299799223164247823108643073,21268923138627950267276329494024885042862877121948162306,4526218304206746112489411844422,38944762048520955705412350458698063,1390610312423657809498199651643826621590589560635937984631839071,5467052731702199643214418286944,13609997211006089767500314001567217160038047202532706490722,69691365044866163489617900804454,3049098839933009493851878778757960548817266,4732929021369441838927944528207367436177209828507978146234082728595924364945143201271252231824432785419714123433091785509864315293,2576639452961886311821034598787324120529955492434365723912854572871746006068555865620857732924964270394931740285919818578933082502594551716351]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 543199928147497672595536762925923034562465473717165626411279615920381042692607345380780829060344643295985685606569957726016105951234395728242787696584919436625128505662334023268861997140439442474313075596321966381578090868933193732396792053439104477531022615884582757383911429935699162936355565458561185467036159021888070863825346310798996936369396987524674883007244134093226334628798751673658679635115038559259022780055053391856133555068611340545947958452300342104846565081915546532047049798207582597229236916545275560396579994199714057000164148525791967540710672332040456686203813960873904671522509341296560271025567661787517189262878485608250588728444681208783139287560438295556945960450681619739581429168535186677038288521518435283300533274638563683048695084416049128909415311151710698776117478513436783560305296335139612920477092701160531549912962765874589750794954641878691107502232852325707303439433801891346566366209094043897095274937920233861624021069376375675362998338271403139040864583190366525104381673322735521770713561036100817933573096861510225675176039924797091553910099277630736336103633172151798534304978289804385726793255989206085870470721390799965204166947062570105508430906493889101352610628793126185813242309827098898913958678567233735727376359002977387385296669553715461330511991859993256123191079521629843575278530644436146279091059696500062711062387063613793687876522523175347577926475018691823376574479951009917856564808972839488504181022063768073258299909149762455667107728507822318523923534238735265389372650618420826969510606495241702675834980179687287530024593884636628674917708267389059628070967799473314692992209783805143334705079029752147553046637243137409974013975864121033236589421123636485608251078412956733891039975854844634771352277450389483581655663346378577315912594521885280141129318582952381131931765092098207897117938464983839448163486436400374068770191551940107181325157369999598477164091644759902390597148975784515379074491352423668190645222572745209592873525045613575426165163952297874512489444259120953187191702243467821287681232719880997215267534625655867686595474036539451010745219361845983496391300439059979051819833602850686557399186236194473040061906060994352314209662574264707254994528920070831059667271973960869839233122590400462924112372176254263767131303112788461286310770233094125611516513237743480667547133229683732500952634153564123911388558430282927389682597836339201073844095065848020241756375342025303657050578508503049969280775897117503805270512822227100708905572272810464287224496411032246514059114885747386922798577102393968738629060996029487333899268210039567551151892532317835964584623461548339924428929705335684665980860080847199063615880515524831037069163988976234206667649535920773973274482054227535958704712476560260231999686072712372069055701126371117754190833603170676733338670160888704896256763867184265579072948)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [10750195229504924530900638385899874640948468260,10750195240802875717239515895265346205591378472,317876188716927786628867845950215517285981264425,38803245692984348953718776250015560152554028,5496762086080466415615059860013,32291963299984711450412002700368462,5476938115176826585493279119952,8524415509204765276198234914872199853029614159648020994286317829983592243714092307539228812467579924710675380078484133,159870749014736843836024435164080222184678741465913918331558,159870749014736843836024435164070318664364458423714725337768,578212478032840907416926284342532777,4585639423731008887486241839786,766340221607808317678741907752102808027208518245128888,570911811031784087796875900380322491,4722653366836945423611607140072548801213,1309661175928724224704712170872331447242636715078675669620726625,93546854984418591344723102215126446600463352699749,572063891550835182415866750792820446328054461720798690681109849502447955189317659791869478841762049328307741107101330672032671,314495450295464805367049479745220198582372622290286029845064081486170901999725335649995644358249023262449541738652414062150773013427100601,314531921996007860314009727366036200570419553882227477880818342906352111779238670206359745788002131445260877054062077194968307989479529430,766330720687396234763624229790458501609437552023346137,4686890870273230378538515097173799241380346417080086249745507921906271081780540202168794787463411968466326916684145580026506615800,159870749014736843836024437841645491955813445650727684905979,228017724356970191847636583023415313280329587548437692767356166934484887709737528524414190604098559]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 386835549549099952362070619371279172675706942059766535299481563442199030885188211102301038028057164662202478432072980013981680306350885617701796630241171872240305890879394088348475565039268944110707018824032474805801749645350077227103987637073509685640326587322311191999763554595877202773464167617052645698441632968406433923118710119614488204817050713589944452804286119924364435552258359318541565656810997668227703237101554903457325250399784202722195962444067238294588366187407833345862027132847143113954203933853062321756301296765468809689803359851459580987323856214569474616187333286213057784780882372427525539123297182697011299586378753325049938786003395012088696207912497265227545233654888283408975877972751463305383738910109526735548294889662831873195928190870822023737569339421805283659325402270884587936741504354397798342242106605993133455107592638357052234792951467830391396173213676318906738583797334005033068175418314571388470661660847214968233905448331148025114311745507465533750629691228254914753315960929390702744541202514026570556433027324638014412390810147579464942840203501260537256884149495841303657111012534533223652788582457707979886352719862451293570776382983390097214898313939876477935598952827978759835513478624533699227710003436880484252319353276088119559700045975969510720501083781176502905472542683635982632075094120640119732155677346867924542775680555995321671985221177462137086444750387149071450006887889109365881936131461215982626560612733860325955209230760342353929885057057221013661860943823648416841077193637293935583324745777347418091377652054170099499240678056401313914972449803381302242150601468558550867599892403170423821530258053583281258590741664497610462691932105219712740664368040163029244364796102530759421138401834006058474420243746629907915017979140913820469878711006113392833737956179945637297061330726059125850634405027386103128486695479653819176467717049012011342460815664343384573759954722735738612844398894075074986381757104386435357527079865432895743307148692420327761525285708928286957486310295962995683121510849398118723458985563791316225087699457081256121561003979233604076191508177427776832452607020094399871275201603873636290940323386722272337857220131115812122299490193859079339190732464339841968987517613149159881342098264363620152333329845975682932820958674762308692883850238561727556574322305163682171456801439440138089055694366931910350747199696695886014965939520611480653545005193285921082916079603453986774164926092367913147703779782689519518692294662022173789103123360382167047650211827206979071931325316813251790915513349047970396728112301218549137651388146683827761514216540034454086013811167509275699943431694354839744205326657715739894190006177739259014998814135379378071936718745301263761742564890750626308385188021395430059082077649491803102608654973800080)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [11419370043260392065241621991400656408892808277,38803245692984348953718776664379711219473590,570911811031785120832558426624695479,8524415509204765276198234914872199853029614159648020999224438930402027482028146222041418485476355937457926645649349829,2967432401262328474184094277154920304843974,11419293821338537216039977538843305991567023310,89103071357774104748339887996662924592769860247185685935245551330237652,3169280043742926342063968492758,1390409297895885779136572083589702942048679384280416673140415709,303082401695420864911396062368702242017,343615903852027070285589506895770361059,317868653633804803570082687012907479300544929000,1431754017106968133516421145350588419522834115894094467431406831,70581019603985004606720223255794,51427927398621752153912066222245836187012832100377081271131391,432720084389353840742005751381810257430137889259066929438835232539185412319998390672641,21727343246505449153615367885478980662615294584515516570979728334149304700777707922130558675964138041197785297852695085695698315567954705279720788,314843663127406049599874529595872300462555241815,159870749014736843836024435164248582030021553183300199226713,317706100406807843828518506391665483098,323762616287290575058659282481787174515853280687399222612805516603410638048354811612508871892048265692872060399126309755340061054559427978,11391492407305896451288183440732132285619158667153734767847059594639,2652556223337044752795161564292600648020440053554561872318708431381803405317525904662349449007826153392268718527767043160302951583311649152441,570977825789833797331625842996747706,303082401695424491688854906256226360764,8533845291507447745933614526,2627250652232940624756554886706819308043500673227041613025166991892180539506167184780971470194972281636640738601921268054836987576866090098147,21727341385389390538338518455569189436447157670108643809203028554595847703754701437159239182153880692500711945308149252318355282909395779644923391]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 12764589292914454774764308450011309970118758028757234457199390733266711135955447860108331284040917664395193861881302592777637691315540267764862583710432328098767936839009109501560449432852633463324354677645310031976277482152947200778874441639937354587066332202464595753713860761045475600551256644919435849104631643681446054852200691648170701476082936056972740652464060080066323610726166886095564188199462902817141326786550502050827148422823084508440142724604063657204141799851401028199730323421588430776817969266987719523097019997578932349630584545669704565849079381151345730617474711857158305372910378108972155885459568790571856873447670941381912431361784647345922393259612636070963568809474439431923774820735755375716452332102055870053543375257363502627056166689025876977024876437639260641377124008707292645938809513283475549581674912468710933525493751774623222765237908585549314482510910572335547848629860877689129322727050396144271157203576593549198870020600584532569795135959606625826646329199484294472239551953312760120688840031247936039403993409301432808724554157786912840975588433844630367281396760526228859207416616484157388303300303983763506488579291733204866211020351444347528285662452018240261177111229788598565650019730004808553821634879861985151007038412828443649727191577936486022107093856601342982803718023730984862468532991388564017348920848115353846891939652598963805885195214233915219473029121930866687863159904142812090114142094275888592716929387466914380712983403429326929742088127536656146568838752876694138464181926805317386488896463232644057686605898418005195655028210919950307865808821658716799742427831343284164651058661058541207232218373283158809940441765154703891440808960890364148353654485436088372784393206647755776975209869178558902011590069904503691988673995257126734044325659737660484159411639368999252904585980096191854461811317224653205468557936403613558940268886338297685627542494096024614909895245191958955334148126344272025884323777463630523836311567331874755683407175666644726617701858042653253065954075914829797195039435543385298970658637194959562672235589342083471832300233796952438610737441950774857892272344927692026871694864192371844060482791707214415536327188183732684845298976753004493364989572891645940629472608734434665424936551744861296297492659842912450463376666926265208039386027937762627845269116325991028612393210959007431155046407133626794027906769875764015135716927662569321862458905546762408010864274203135859515426229095442579179917178725974764594204034328504543084213750246933486119807029143744427615784523182151230317227357151789195901963058625581380245767099743274976877398111396659643161475088819815814084286983829888513539355688407163352701217616280841029281906124452594395018079395565146401365456080174658659562860384402569784119899029660900354305968730080)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [50423591120959882562621525487545348925663977171820125572931118,21724300990341037461414284635748684630836306222980965910310824261225429121434035025918576793935308243272446131239858945368598040793488593260748379,70581019604872646338391249362525,38437452651101819090262131823972456899354296,1444346320545128955373241370423193408321967639125549692267613746299213076004525521745758710557106667752613443051729407450907273305003834911545590382960346,751348133574294689969554751514665679442608265607683819,20742921027254307193440283449743165674799858306817782939864664275796106546597720480141224055160000048389526909620021253742383,39526108290613608463961832866246361493897163880280047121729897727167122551272287914853470996536260016547410196725061805752840555175783,4824438933838763461391021050241398364843283939556413441620832435719064239930562518428499299831839650481200020498535451155715170274,2627250686752725024957550693250894195842791279488862319564604510680077582618008107599770032005172515301646057745707222026124420567381615681511,212691165057868771702784697193787465704,6567451804947056588318727062816521865169751219825153987669227854251741022940047206558935399225489874827302380540165964348118644499184534338681908518595689769897526665215]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1404017194297603973918584384284187613478400866145985093011149818227663870896835869219434796752878117993624362306636946858510682882125207831064045200264193297353213005007060700876950984405073581591979352008731106191276863719988730146955048160301273190156764814964241237832422984791875310915693981322824937144120037056568026675028108643802313573772839577696691478359682011135448221729099784857530635673750571093562419392533664032372150760696164068066364889398142347270886367435661402787608412585396255997218397543609099276492600546890919266800234688315728953449185765700354295597438763987480796106293570520748397431539364990584136712029605204117227428447600880451527329615293550215205426780293952547095669075629759820261075501144739950393245106696934107660565014931884528306620493818340740271829219057337855097627787208089271061552903459643791640223682614477974776265221577446288529999215204845827428528285142399458173610594067320057909213981247978827111536770600249029224671587639136843874461294489351559023715483245721718189012766066513634902731214874434462926426782457957026396009052179210777960927709826120631699793220196806958044741826928006548300798339764069855481400927577383330480108389998886141889379838487802216132539573683812618092799802875128776738108640352438880524388898499227973103244711457634452693579283866818193496937324661920436572716914081046541342476790933318082934455578610947501589009915450893571812004444204823475980968625502236675983156819990820855580935433515645295784105908591403945724302960099681348236201427756618139528895826037041448518489132574308941905516823958272221187614630249459544889790591904688944830868174583956648286557029275156889907492302892064965229103744048028178650564252011775785531258339812567610266041720405713526489753753781828028559942685413728508340139203303211066354526686522199900549673545801740123369496992419756861180065270346975559587426196925315052673324608332075092909628018429735905019779698691401160020546341734801120715000421524817600620182935399561875911813647930845865644854636177295379937488379427933202099904216551333627392193788401440556035537847852946050685908906219013879777823988900455612972015402134506093372524311720068250948070683544091048254805699007075816517308352153841263228051998963374691438095842274533702053078678712255800274421905775419520191498979843824061152971015230998052991697752907454979908602123800747813832336648416230014273798970082809454501077075837710175596874049574830934879193107726180848009970528356402726685942648438700089445029208821215675106706793069309554370320773828117255195681036451522704654530176781732680394236342612120789603872178353567272510525298532099063485420112707324782603170266538842120853751954644513655094858070425108363295345712896999341342395564629984842515204478733740)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [11419293827322253826093745420911149172354457846,99755560467025858143941892227745792373430159810810,309093609858368444345001629736172641438243661922481401858697029567390196142600534527894285774593535052246526409679099,39526412789006091036279079558954924545460866304959602173986435984287489581294026578324278006559748293479146418825296291600239717097983]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 183478268605329275713034987716667940243182213435822293109068545616525422512117998853882116862943850000539660753402207599663040867726163185590334957872312072482734050907512297670879775026419703062030933667661150767316712436753085760758543575583318844129527265543429270908471135917212690305814466046977795814476423220582645745567344575405659753121748582717222074610474902330878687795807677794445597384574237249218741230839156961347264121811520235465792110499799623040740719362340030021140130812973534075841312711894635785977339852738714375516883096838582691268755758403493159410654170851353566006964334758459289900981427479005503818929540799314928305595648274964757114404836543958732048449112796761373951774156707399505717062732602119792711957861293734688514461481188354161880542847284610487771539490456967626383921550047347198799422621337859673338840039153602452016759596837785545107921733010857757657168389176236577163618066681619190131116258938201253952607518809056291343773112193788343534788629285962881017718882860149615430687852678439459058790046087923884999666253686226142130463272880450182860745829802910395579532596715363471814438902632292570242693281331569901515539156158016958241222094610152392452524178686388582214251391845503542054407734597114430333205277710617520367516864900051666016014256291678399526171415251968025710438342719413877199808381782205160111908028479289938306815880036309076746306315788186463317203256780424775728884398840560450692214489628615175314460679142571777637999763456866373761852372927132639518880732763951987424741935817461307274837773016429620270908366014538207853797383830719954063374918388747903751060892348158813760310860284414890763127428465363314368272145689032543679189705316880817613682508122840433702503225312010763150652929729331066745472411849922487201277552304092212316754959532564382806122737608562280072534903158697436149366629767590342809802436087988269225870104051357758201439817519413454785748445303508494776663118515715432771184647279934735627286632611475754105168234281038332023411311745416198520839091441812573644805958017177989761251402578423158390297462657861105602703548310792382608937155251671362705489961818919945976116866594024416708915530199155281792993419459604295966062011183992229070461908849734983331434925027684112932466737706237260557897921346985592220714553470622346194317399896028481033954982039592071457397240015170430500895651011674130379167574608894113073363844167408310175540796859519197421628724679371447658253041250175528557121918238058271760995244577070379435178530302735600892228304882454394221514204619741751457433911871220111478111984126612486195538664219968324344800561954932225070546805986085368221583900975294060623795918837409977131920809373)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2532094851959754296074253350798726278662092078468967644026448275854016906945000917147203753125492569145264609979543953934,2532094851959754296074253350806874920012135120458217296301892719611959424180572099848080118403888979301811095782346039924,2889291747282944370669696835959211693825864207858704231748394068411123982201748432616284888767315961056887350857039017719015156065019,2532094851959754296074253350798726278662092078468967644036323111272975134798876325751037565049130345589188390089826345844,2532094851959754296074253350798726278662092078468967644026448275854016912425944294798775715379199109407279454998409356229,71889742223005942424998001012822961283375083499497375512433536397423425926559739996064844384139503506039355957228374959050,3576047746868350706932928205442638139195381727136951850405471485856777140679192409108821405457894415777771851430449021670295152266935490096882323956047968977424460560393298948236267,97546877309306569434955857671709488318988691531201448916877311478523791999774767998396804933456610228677895458814186360017963337791180103049449766129753311519741,784575263283596716720884658846138448646484411483990350936252674794160497663]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 5920319525965537200148080004223786671129491642353649706533104270810177687954638461030242898931745490596060278776866487097253736458082683384568334555903442295268084497315444339855659715724276919350171004092127835304631939840743261607851406461758963331883721859365385598059309749398811686448445177659830976322761763496093166682049531890975909118903240319838595538422753230397967102091397977355896204157903408181097301956863093092551700223158916514485981788468609989098409953626995050068775654967365850569318419471685461125470206268904235213156904829093111740460087042242145493559086878773866784216468022219884996501241292975111303621620199010382799975108228044103190314242164343756144269393572856767433576579798770134726426821438477842322262198804455277761371979992532464103968595037274272757123694963335881391426015640158428708525151683654825637324681360495502661383310920017962743732995823675875048872046663127209070470837641513623458831991494607190092453478241668265157586994217864701142953115423691690588445770238965642500754366081541857548742413793074587142691275247770699704273102465372193713071672557645726033111767731666640428016566011039544076256592988609930118742052149112319616233272691679262932825970082625109904163066269324635838225173141072436451666973772089076000993808996882688630731984820946874388456084936434673779913676333321890424984807499648455795556464936189667769276296750193781184297884983051013425644945698679298901186906177195047667503770261552007297421118462092293952751905348115368650353635289474064975305835030995115054795982801268152968427641924544449908307809987413205282312489242296474527334271631093570176916739474574024613260018248996564034015874734339529549127538597426811789076146830250816081281198749050208502773434714933795011281400028103659645302627785673421928940627680065816479889520891038341778111866767791085390233036791470807518848920379257564339534089526333640370893410309457794612463449566199407720663477630988703218744669484826643706282211304937232077514418574278086111618754277264249515935336636141625420495483927187525188115749992212328650118815616282210106263424672133684084866956687490403638876852894828914131484121616391892473592299836266298338740027864363953931197850989027752215069112013280158443383407454753531368223825614186975525110269954666387415365637763503881598135814484164654487694047157832484653995897585693362844280833023867903087925543163017663401344660110183735392633236930680039343228775073210299676002198040908712291378033569714739778705771719985811956099340763280547117409992104939848373408681363823618943234519650523015881763362763365883765080610650595903797036462751457070128966822218320242624325148366621131789878963011902773162979682366293277959121200635513)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [37731153547164116741333206754903886894316853262021655500329227242112525796563828263320396097469292167721371411545,69691377136631531492494957651037,24086198779155688579583142302613538644418208862,1390563038001208061875342964171568098318275649685976320028288102,175401517386083552689561918865833988542398756398184,196734100451948944288804873913742074987,38803229741518044597930287319503132826182764,309093609858368444345001629737167348634293837946640614975099617781679685678565590020037003994957933186176082153415802,36961838242233895130197110287534828074148989,2463369306447898536874749225333884751522674589672574,36961721270170236347039351903386925824844936,7880733741073656192465740937,536106195769413518029497834223543436,6099034820795414104888659861183667301920344085117271513395670935340211027158174,1048517509090578805073056,311810386104683416773501146569926058254933206183,4753999269073820604871717430488,291119349386708020956235820473979610330,25962128087993308903481781278221531,8615847119681118952646288604,36707063115356751601392949715145235357607135,1363491687976698190085754198604856790509891507235257946187343074,3021869602897763608088399082635996689442020,32453885830527166342785341260571884,8589250751613829999698683119,32454083905769155516292615970759924,2463369306458787572616219256159842276107475075835129,578199039156478248738738522048013653,578199039156478248756772711766795614,367552068663488640325878106104172782944,8615833542823565050775151970,302790409756201349773061272433709431748485555556,69829974032504865513560273386077340540961129935508812975894592499112699546210840880617210940424173439512116371227658003818,20721134342616278675447857381645262219722760241438369133,123125231877737227640,169747530142234374631248543139659884265062556869561881306497,212684349544309284904552044478621721987,2967430405310508553880243159746167185712519,93319691600272309985501740279027790921253252076641486819250111623832970,8533844848983805534307460492,8451637450077722649916712339,69909260629505039908664060519830,5754278352894485787043431348256051835343218084,27720473547615198589578844814169930886432408441375669776027687617298539943,1040547717568539964187287317822095006350552872099519587763488880892013350886331539095568218448722915021149299647992,24015403003335005581428613681817081,69821924937819160155937323582026829538394093909127551868484626175955445173054028862532394194769706174267738907754687997437,45515955690520831269314645794792959]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 955779850233279840354561386616268156544434920610671548826175328380563431062927330252110570348724478214658407223375593236141306270479410417567495853660453268738956481444791428858194263834280757102674752696498506563167360371760225610729562766031448262129101663577940590063285327643291903203183595952784442515188440290186486165518437767140138633905043345978388934355477760983147790041078751918221650365675890886622692471391594388667388606437043899152073204913478377453696600728896134489523257457527206674167181666482826188877016806470161335574848830471701952989562561415175325571406433289183266331765860984847636852923257140982784671017187873363102647834762296288429177955032276854640296893853152710631482184601596338854378764819651443632963743514854180421013354558683775816152277266356996303599095298596509108175404666069007535596163272654711959746248885254558702802198169591021180246294237031628547522570086499056497872575221314122052581698667852302848089181295030750244184048336457223673995439968277961261486131414925141593598569711572416951842083707647028486698814678494408266887696605082301446503177763137397074956412147640838404438684302571321947303746935384433829301939391710546306208897293009759274018229328051500569302369545901371360150483906392584660975111497674779103794441814832970865832399823830182472994626387974968124970003302583161695746866963229732627812172674391212838587788814177308522232179426238202992548212274668998792196783292670123477416997467542951698168914148748020267041729256999513088915722535844847253132161884077908055019947054245262129657701082319921820761899298314640410305252642099638492991848474910344015453807704276419996907739702615434304956719465017267989941685893042625214824219562749868946549836557511683308684253843685747955662130528295681710660633422504732412136098942830295259506141748464881737782193253728036642349878609870814100532193393174427350310086269071438709708111843451328635754323689801323418985711175241732995064769210696561843120251719143305763498442588713232074526641571337591110337637017925286220628989703389762278833466690672328518422601293090532868830413339024304843890579910780587731794238662868672000521367694573828585527950632736427721880022120230388864646162104045396826083934219073215701796086546683040768421037473062019557669342461236552794382392754417727589704671400381803790730808623403295101713402142540383523486828099068012540695776008089895734503467744319143117543909378071984419327466910874033297738330230747658659836100098495445075839246371078643463005053336121275644734594393788742206830545097186170676686646836143808651011532326197636642560642682471185316294934193374061753866276826285654807172446574311207047731782911060604630681532756084893074888919976668078208392026601033056252374392761358100348754260128183713257269359707026821697836887584395712919725383826929699055004087251631622234004128878882323621831894190194821302941937997121102173955759126020773993486138595181188918898348492729636613)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [69907498015659915682935819314743,69235817621356081910089396627003,70580937397474190655024633325121,1427333270139088012409233251116060234999889925875507173237630534,70580937397621764607614309738060,306806014093868873568729236397474122205207635536,7879800040531506121725290066,3644650234838314113696827483732,3169281252668745956693143201365,7879800040531506121725290073,2579199288339713026758921670122583612676315926242911,3169205088866370713557492835936,40891873363220765287727499201750629,764385595246623754723450794851850952874133242105790383499455224462438409844,40242836263157024156074383848744565,25962752021862662169265993644680860,51297048954964720005032188570536652922591856039795980580831727993412242792324900511,20317609429012190230114883726951036925428007713934255777,35977479111486407688260523340526526425835171,38433064346607223384994553680562180223674022,319035490404372013899692321789979371179,32454083905769155516305810110490286,70581019603987148333339675502259,4736724327786591513478630894235364533940,319035084756178731941202820753691289310,766340221607835540268095543205426771584859460503185272,18198584218169183182351235154425293858516248448,64284780046424037526341204169232229507150360529631659908671373,8523184196511127948722817820071634100878167995581660054764274878974982981638331886560034935851937398145792185167095793,1868685540437103497670854701477415326769542446820983425173063938352311094107795946650462587732176906232,8262800934413476957375408121,124842825506661606784458901241894194317369331798338457570693022767871967536836613266057215]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1646838893185380254521585693950351807996847902377654185103947305676973116847754632692071022181125834764660901227462853059978038477612436567997599900169814488813666570409144133537025099842676778864430599952933866461582757721123188873867784048427249652094474491376008844720799142776731439760334257770426865655523319681111166747646269778511161759673325874938877789369223486571004229803447497796842153474706601286667621123215903955507792456851397764770881985322226643541688423214179657725317367585500550202012504409034283587867054279549657348805207315737217457815871351528225776510744807067581066730815627053927356562419226265595410608726852625871519493528820944412911672618746022647662978581708487269158298824028645260890305409973421027024995384530159761575892540102070941470734711239322070580675353997061729964249281158485888545680157993568270685265029300576663386154363361483776808548790654375228829503152881066480919030224275834324396719692915040803939973908039982983775349920130522958557740810672303951596563999052107364781544912796573816831756097774435550257047644702249852013037891247913242854767003951891424443236005903961564197947987984411176475578993081195071381157667962396221373918239873515622727905907696027941248450355728419939023936243340240228099049198681053029995286883413051462526699560709140238251594062339708215530352794729924265785864521983787897634285799705098363992002755447324653776279754891207714852881405178752620285267425900256066906788902205047689275454197155919785414706627889780704188250076515970722422789521876187052557056507895599281790814217561447357994375947887538109991750594236969938765685829815351121758299958973604998267718970631556076902213056696347541668917808566601589731804239035862663670457789771923716506341619850968783795902079937066978835891453632274003294001262661496451601728786248427919544956236070816504684221590680261768364158998025347636944322113865942920870111635285205821406657667932534890327249325268926531659297980547783919221306389984972745576634504630873540732065121012001165041248517130017814338089592970387452062896260889857030310980878226242883191172812164869154119998235897065876357561257334280458429172106576548591320107336545964878092627728241378968551213563224220833857906801070671272232127868459253699629284765208669894852763185696295417763845862362402477211100316673698000043857801275201385279502665575809023951297750622122677517596848859649791837577500943657954048898541148573102567423263892069952209190568858920362068941999887457805607136978714917554922746021860864751938751123609393217325321024141007975979671552726963832597366074652885754106024244569187198242715397164160956879280355040039748649812556995415926960558664751028361392506471311370724648870914695805800459015053259095190134404789848857182308000195020278347960170967346144264814451487679113183691553492960925953277011672530727808966146981483518865396267814008043698956547137693105562220614887333401984284681205860751226549294665960177)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1040427758363174798428078347176713147079854491648151862153842148312375852114655335899009956966141404937183354267713,8615837084598515163938793538,2497266305552106176286262426895249026196443083417670,135574890567,1050648615683406520635800399819362669877636804935381909378523869980273752933452039069177754569998687889023935031371,1057562725047092685658707030696310478086230814359368003077886134600464576303389446326734884421243446950749951600718,559878120757253355600389289494292569,4453598765664889211439053914544022595685,1040542800307507281707590006275944967062346478411399415493886433450382986237867039227885872324932239848145447659622,120895461284069685629302340061393573995897115976553756522187982170756925939174041655096538585518163747483527288,120491805527655433043258835583820406694316920538460139044410166535024827512982468328876215320170781626649913465,128656660600580087624593357971095836203552691899899219844915982803242272951857474245605481369242829070784374920,570896480361783624690214555511236747,29856945022911246220119567628675213,8151539913789796376506345616,1071090330323869965518695384747573170527080307036433417774681285806878817169981010537868372492162858849027288574104,8139956759090802884378670865528438727617471232846895270355506800760651698985854895621985563868468298418392736926378141,334986226591504511008185324701949405351,1048517509090578806646967,69909253371225737901083247814846,38944712494650724258046939850909889,29856974723800339790471362243766467,2521466896135075062695689343867439253848588708325585,249909548939921379580945111863378225538,309093609858399803505889429941586963050260248775101943222387830592686000576571569700454631524921821067012621478242754,309093609858399806787132692854818758667603268578273406001522826675472520143156518671997054581388963478273555471378895,309093609858399803505455524973885351095799404702023385710469628569151091827900029430601864704066177787733218569595345,11630811637488325329050786222730360137322798987138227540806688841305771842291612254908500697898600147922341261318342873851266647346751965,538680575213842416899584090111234970212184225324326878293280855281580552996506125562406985384771612532945980728967812094208490,11419337386788289903666587921644752634421619180,766338759793916995195297696270913834044454679795050989,2931567749430542671314674821614,237890299898033929146377625422227422767621258531046579921125688854207831811504935963638945861708287]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 12827010966645371464286293807444452947822905379881534959032693408615742969068487243821218380120002239966526952591639759639220235079582891452618944429260504972100546902832778507028151060461489392389017823829166772878871165421052616074329463879076827449021175288018166086456613556130412014932172375493135349137522727356962195217224822118950681236132257893101762769999024051800464998235622374587301095102758706491295455664581632523261706245056087655081125640177515628900106423504762756811130993049031054789834488200269714825137204908480402726307138137467801249874899887777443513010050152418451124912685432310656427680540955326873051328207554831414880302390001487231502466550658811391351053776122703450277004254402888792290719101481596052310722415666650001912603575374054349000969429323415880195291419585511409791591156210319386032586785226574033926029599444699444318067032973842285210806880841597163755227965242571046505174114355234447573467480989204762417204865848842770825631148890710685164913702450193355618973507142996165288838969143818189318595272538194972206196038547588784640134674514083373346857139675398885431479006142440112516449118529901595669598403551791627315356748871890097776091208243702987146295985662623484324421049725212711671238802301168971873799409344057860080781344290229620742096946945197238614654682058220106080825268219393347096677304318726781490067874997214760667600072433191917482092448864205139131580216734373699905478271253468959151357763749364527917074613942328831708547226016183250638067808732266938619671955225652395355815201585934030078888783714543711994893685271600240466794877839340107690237489816548324985140993701577991053016414136201094574932463832895550046885633973519707792703049060741613569115424405854805038488239011480576407037477714666846501995243698077405008725211933250366851338226044212124691080986398321692963205168094992207623324087759165931983032150453360105510592212195532948608959188807584628390088800925523673852582612098657345472748615365687706894754655669505119862014261480330025616491134801044434633668837072417914680390542051180704470293236642362041305239634719545099227435278744427858208935927626625020484874520312220876131027670863493821967401537882383514633558843835437644667334745505488047140239245685428949741169211125013309376330363109566418128748779198876508129517755075416514899445400821316700546212196347433418195153161547758645577882198898723463697630447808155126349269480667778581411364934020537294456250821110901759591724113727496344711484970939705047077980027975211270036082674890349735102350517622546974943877496310081183013928693899485063970850123262420964375659861194902040624495152898053025615831710017348498985045904686789318720568546283167757657043534484917469526949490668381571544836227969289621616231674076955831200433601577765920514670909866395119990668167187748376727943934993172971304844843797249921629613285305276692811614623508727556)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [4736724327756878534389499069343697644145,8690642723121028804251790612228292799222235669415083550246864247196345071419930193591895078883207702458239130261367476,294861819739838949280120990842162060450134338229,65756898762549534524563005728591025069917659739300852048095366251381806391842820570081981206887794468811754036499287485110,8580824120582029775240330723724611531696050252947067541650348935910568312745700187761439479372189701544910918627994295,671103149185890638200568361735399569948540094219699506201742682774560524677985224409749921838317079614837797693795000,980154761518867142467469750225708963431250203627079365352445819634732563616414973292596827260963095716564956195513,366235420883517489841219645348965611879494597072724491932513649604402496008678369338862897659564986893167865765879749095630940858,370973870067805991798506974276944514692984601840212459712346012168929436720260249065737853919996866054955399573675116527955847867,373681555315970850059814019378646744872121747421634155586535933634373402841164180338237828925957939861691133178129612203570080444,674797087266802620626719521744788033742766319776305641826862835281208561094063087904570009299712540456163419067886269,679722338041351930528254401757305985468401287185113822660356371956739276315500239230996792581573154911264247566674622,690804152284087877806707881785471376851079963854932229535716829476683385563733829715457054965759537435241111688948415,1071090330323869965051350438933392093131236631920809510746232126052460856745717884630125919647497973888056614300352,8663553843824311621937507627973670930406409957613893515835957297495138405565327716926169720829048130856911862837127873,69610099752657686901765394943480227870451543746561205647322279500105553870481851845744429956701747348398971739591239903938,980154761518867142467469750225830387649518047380018614216432649349600090767010055229975769745459766704254060964547,70980021319674951453303596675015273354187199379425098367748378725362591619011588626263701225333998000199790226744857963204,570911811031785120832593610996787913,4605853704487807219401026215198228380653912751711627868692532622328189184150857942299852301318017824271215471,3169280052007283877461758487409,127005341597067236136233566926478333606179165107698057435824918838883688481073765183795068011003538576465046386,127812653109895741308320575881624668209339555983885292391380550110347885333456911836235714541698302818132274035,3644646609242095474844290689908,588838146411231291175429943692671537918656284603014121795046249468830553279545921434746585867978045238601839220489156527500157,69610100987427435220935952838653546438413379259600062561360534924528518148172997528488427226949169202051208553658774039428,35992595757355279197165471778961212500454278,309093609858368440517045822245692133336343661384459050288762407780302406530544864262770597229364509198200205943614345,2341312180540010392155246969108659447475083,1414231471828736183710337326426893515542758457248088908109985845226211677685610691464075927629257225050681156162409744505528305953698,1038482426398829167848355,300738741176666369423335599917139841088539962276,2532120709827301112722292895337064352328745843998855594010350388491092730241758248687132348826036273195068193563664821157,3169281252668782003083959249830,291121621600943313329644225852143152039,24015393121575798863379501210184616,32453885830527166577005508574849961,40891873363220322565869724802788266,20771574463036098655009667813747627,32453915548341516769867291525786540,1393962083348150193603015755314243567004589,1017130215942058372807386181152894240963079962523343597742171101317265015478009514173559101563967812689219991743408,126764632968600562609,69017936546041208619382311562162,2836714115766487609950591877813553600768948,2853042352466709516532161507988537532853174,4912455596463262281318677261240,27585225975720745908779091045034938,39149222196315193482619665715556694687540594727003380334180696840238476817874087890439583703569631543416893234637486106300909835365308,8533844848983805534306937790,71879657775652450860890700932141821723073903650320724491479565399731784595808399945809661417249155346735090045817148517313,570896698239230686653231712162655170,8691662554417304413943954489118621705394753545542474178287636422136929614302854408240755661717307640243772767137278919,177986093759715824246026882582054875016772365105488070330700956693175881601584331507102296680687773570282515695183346914657294501412259396368994511871]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 2959066391995924973243426273590061790979284954159419985209114047231471341180036182045311581772499471627796367172114507401724346426901354578159024421132907767135825434768504595881595902253674464167354620285631449852976022766819394511793595163833018760960384193259830315346509065078561470432475588077671314191151801917934350170055898414269602942837303162611884041511600777993195792970737020078091737914005607170230718228164041550785818087012411627989571159424982848681756149842429097675153329599113547575242418626157166118166510864590450895592808480140006437810891314519825842294151641563498586546551498745553860796191836723405388770797929988954886873514932605979165364847695121636441859637307386080693913054941147028393268381300914703380232924506109593435067822664611170067359531893793304563546182538113397356215282487402752272814515533431210883441933118305775323696771106679787860722110810343122475624655279590146664312202160805409687008275756384514621944106534074327675711680326716183076015199775904522266376632931510912620973433449033097429621487820555657320708356619303918540723044294289290866183110562679614464736385289710372764058001020411875003994018806929502797541297887290636950075213986234402726681059560452380348608936777175045749763309552915543565816845204158293594541266524902076918969555867060450030813813352455560210160727326523194534096702275673383739914564166825485824795457797247076586332802516692281167556556248925355276692662211390513622178150128863785748258084288809775616030751912633606143428267598793575097116312804382180261025123461019788726484890891656115160030903030968037147777410132094921643346059270647705632822510418932959181708788464353168330919359441310687759334402897600611817040863205908351036902445795270179633660234807685130913197141491203061641773213983977629805469991421940501384021629055402353562113289995516664035668353701268878503756534805555071325726073916517286781044067705000345775739398353450529355225564604959659772331302320148274898432346568098848143374881417685809829729865384966878813828218083036170763043847936065365132897881744285132107425209707164722487408104598623929111716088762206705716011079074396929090066755038144215489154651963363756559273998657203865188200406839250952865926300489725540274413172220984978017643750991447994544816307358529776119965763465461672144131241768272957282623005364650339661663301865577280296624033334635536947250049941724646338094763720543785565147347655701434810041439444882694565683661138823127697006912407407937571245459111554022200587397423439464094398206044813025129058874588001081685887925415910148271343072411325801542066829657414930966075526913930792953770905374932724054961909272804824775174270917933798852942508393694648764620614955847038766839774253599460395029022388590940152948489904050576722785940992099439158072248961483521570077165996210960959715958603506719138715813624074909798466449177408930780677618223362038136439662630018200922800431557600197510973857048109247352888096308156192498771337825)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1071090330341788470469047798802599122121717925620143430788919754360124033602878098728892559191125736238147096914984,1071090330323869965051350438933392093131236631920809510746232138026544128209728669962886018663497116302896034589909,38944762041267400895804369397394646,40242836246231619959664596086074585,41524357311828503497881665786438613883130658471508303560895097418179849444,2532110859325752014102489825577039316425294574064037977648682195944465314133386249328429313436767020416020526508942666984,20742971464287870283640891325464015675042292635047579725817110938070694530445273113390070289631689657627841394474376254041335,35988370805683780147567827266219053303311608,70296009878328202699463052392562648997904582684805992340479513856349319483115176120026260250694986301509811048431413734651,70971833087706938807600796861618150050733558060150053918780963623816058804592578182372776377228457542023070920646506687742,4671454717468771147471214629913951051942269997821460626862981791080808948631901792752747953930904042917435324574780038007029345537,528966688551307135570590763212451080,1027320322086601321428851301650349375431266121935846441159314486273549498472641706612400601362541743240020729376010,5476955045451900331216673877272,69691375927707477293315879185691,309096015041242321256354727326029759657538474073551735962771909493185286711538920795215525559093688390555569416678687,1071212344503995058148310361843148269636063411327513511300456986644779243515306676059564459304245234817017516764448,84326678745616196021306271386748505538865912058294015472196521031684581082175327995338900352790955655403434781985,528966688551307135570590763212451106,2967432401262328468137103725624361966480675,8359164087264713820669660704733508970266455896648764843212607193385381993012930649622184015970475907197127224968981796,309095563882538087659195621418426121216921871562189743485705439645595813596990070616367102871397694023048072024665381,81921771140855790795947443255636224422833213128211895924592255076835599040457968949232072578444952503498733366566,68258453331946227220795731708896715217551667542223228460868766403355760248438812097209978317795647090234079893459264711975,83124224943235993408626857321192364980849562593252955698394388054260090061316648472285486465617954079451084074280,8579824580436797486476367802646226945121615165347684202706412186105368223914240347506900891862444838191062821866941737,83274531668533518735211784079386882550601606276383088170119654676438151438923983412667163201514579276445127912746,371650543382968840038256635729742251580155343193759782875458781801788496857615482847164000368829963685376557704775619557185400107,8415808078533438025145149863119662083532932070898454045977104271552917491532520465914661183953534492435514609757170988,81320544239665689489607736222858154143825038395691366037691188588123353530028629187705365634858451715522558012717,82522998042045892102287150288414294701841387860732425811493321565547844550887308710758779522031453291474908720430,8359157173155350134504637798102632204590868452537127262600956406185442502247285422330348419311863800448240080883133743,8358188295563726067021132341272792725733315477517067742076780049109124306536019157130351929002271090413455877177716016,37731153547164116274053441617027712396049903497357164398234375052254429142578708205883232615834034093192325999934,40242836246231619887554211526126913,1071090330323869965051350438933392093131236631920809510746232126052459697068852612385810159104927490448515531910482,196734181878692968323995854476166868307,309093609858368440517045793726691019948440809450349890748327229691260090502395157136695675260187255232290523476766037,4565703445800262724647241468420632999607231161985189150792864258948571008931698544633783220548549299066431449261473163536226168153,8497326629963096545625658562436551253717229461250147173745395446790228743955168062789252271891279546068123944512236899,69610103450203569577107657438604014184639848336722217552372687178699391243195416663181316731529586549110575961150498909548,65442658104313403775354595814767,1037271317134167058792194648734930572963528986969012106170092217625760299934481194044754166996718924461585983450480,1037271317167763229924861711893292207172055651140836788628611960649260136448938072112456581177432086860660090187124,40242836246231324685605844165340533,8497326630330056324184070004294282596965563371777597572012320426639127695388616437140777985081957161390349743726636411,24309189896257343234546566308636460586505186684,2223851021933590152478692781573051579795678179987299956716004879430476169999557591362141140984847966048368691187698635511198266797443,536106255190535403727764223521041797,25962752079892577304348280902135175,40891873363220765341764092290706825,212686864563100137416446630164515630474,8774372437392076608854361590377476359840385903161746494195130478367180763777681164096387187704480411609394399636729227,129500668091264433940866140060567004197765827815913147298451415496136660570258036654975248196787355323436477837,309096766574868808882987651959821157211619912405887657039917463803900346224236832508509901027746875993641108258270659,309096766336340467861608019450325238321380107910016552003216600157600073738995890135112212088074592055311316944006596,309096766336340467861608035751586706327599342593056152174496877795459321769148264094625695435916238343466290834943455,38803245693227757678422257218138090881068512,38803245693227757678422256947869334532697569,2341293569887230814198271566282382835658225,323800251339385299218244234947434594845925426303647677214818289432352090786563418320555548483538128456749588371174489991442849201194642943]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 3921563247421106564831798339130427153184473464590340624658103540188328538697109208025447123715845701454251771240893274308381511338432711758769521597824415007456248301164055254319377138373170891928183914992703785668711412408858231092400515318865398528382378525344698895701562115517873948091657207506812595511446408849779904987764827202073870644476344704169790170875112932579097804851665568666648248145020768578920972707507296503704122567302980251033618222428754465566393756871641415152044511926299339270862629654416951682589834628064296515285166854420629164783280688072954100111216588386552228154102188106403526665293033635994025122034205357942929287172234906218550136384697756172210884715046298100441071547833525114482575721159196561165177862826726584909879145207018690950081266167567092602543959417937790640197171883202960455581547694151414238781752628890675291965419794023282117256179708327050340390297556856339224384245495982745835005707166811577788197196300099499720516629858648247295393248101970110945056196478609935654750972024121205903991760770719436801918975788506891009899229853204224704584963886528175021246725649683575497197232594731731665247514812014856203597532751940241065625384130308404387865841042761248608614361630099163684528789738631385144993557988834812951345130818859531121408524534739742395499275515337770685274707641059860965319359981335311107866695552767970864084371997264920296829399127159416923736063008889364766579702134554139671427978746920739088550337138730586000745522903105824450178212026154768466137790095199544942441851300340217839304657522608659381977792175685648897587916410948368783262366341283661624786604932866131720079839056748094383933198811037728790903433761164400527420670214841157242482315437906248223321737700985067454973508531063043854076497348847125891207913100874332678063338541186399784475698744875901448460929038069007394961064996498205892068140750712055956796088018709352223996772696266445225120926713717507695605088663716543997525554055011827713094592361546461274951947771553836799111383472266935497163976762749032298209038520787864373825386977771587207762371503964236671309217330586383650458942548301544840875116736106444819964640265807438598943085483379786230265594964028592848740818033944272613438376967445220288989280414445619752614866489980034512828651166147954653032620735632103807998304129774817121868468636587955821462747413812933865610901402170201072049767016933324460532440502417695142510049170624638855848387499553664494863591802366683172623330956505441382657288818038893826687793717077054666992944080682782905473644794814081214966927532806027847423841866935693587851976346701007441325177315828772931825679675132248375959873626304935119504321975370834494198557599001789800188011314873419577080870735857758367813674236169292405392191916855538261070957545807085749209418574509158980235565706988239727239430602465890854544812003150781064443898013175950378826255144365320257463729033086776303673857794696963909288264227867545084509616994217337609093559155908711816)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [13339607518417384019380496640117368364840486984166449557055,37731538859416561018262697686807280068527845203859442383205133420185983951472849713422837682196210703146030313151,309093609858368440517045822245692133336343661384459050289967660383286973496307814415595293075126292614575690036129493,82973918217938468082041930563058555813979572943589056411257356397914603897429692891942928867525669641369703001838,366887698549769656111057310339451105008,69691372300930018442830211559213,8747283107138433801686965164929568647041537967774612749312117412922311492876551866956937236636383344986716790040145710,2532120709827301112722292895308545351215357941146921484855749480533370435860135512944807513115383460196785799072831352623,1071090330323869965051374887344726048504063644767061155091541818679189050039042757770581049750856258410081729752880,8589247504806682855256207153,8747283257500203065996053466134986543046357806397413439184627909687543922997198424580997127723955467659148805042974514,2542211320508136983410407042959911657708247420814942056756749207692170445039568340883942627864857006457365224647169257267,69691377136633296910143003406132,69691375925493147428529279971125,38313243082525698025324901408893797280100150,38313243082525767351176027209803820805762871,309093609858368442157750904953160717065741434804860036506130715431121841764034551860582770831037398387408472836779832,8774372888293882115054998995022758801807872779323642148224227058681797587355708965173788652660674144285171660204650297,2562386379444690082239590019175224661402533805119231403118207519405412008788389334441389106432445905411209176013326102330,316485093675216655239190298851758810548965637062601568186132265602419634712078432805348139574301194235972181347643195,216635810922409071805717314857615497771397856070667206678848061591516258390639724125414805134902826044846207422774787546135244604,71657744445442048828892114738787065829990364589807438680032334833237838258675082954087377169044675863599983741594528493373,38313243082525767351178093281168873294507838,309093609858368440517045822245692133336343662157508565960760512300318821584638731430058493123501953533843629980889070,2644369112595446701034958338626668830485421453632137349282255824826218552670813747567795436958992112950150926857697962483333689223872063320063]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 2645382601917623734719432958331401483764813812809675196136359872585363201002597868503166285124084763138633645466175372762660642660490521701995437806686210444099869873717083524862913601721715506755589703616412900383370195453177075242160926328494498425511623031775439029244295760496866066765841513752618108188051912478978889939720911713818239643195007948195876393141014531738433336671474695939157712023047475716023031282108128395429877281675484859993566216825808694326366637618701697955199414475557160286341220532628567945639568412066610104295976077466043092569983913355982008436869046470663251356526399098713528232803474752588473170919145569233016217243541813103121555387364426925917078168967512043977594098492440417305662107250501065385323929875320403861714246821349089759147499119062007335960334210384672632885691833334411130858135205687553649802220359219966732442735049506452327006823412018742731387155208947664615726333680705575914315830705622668760386497839543406157610579077549647228093388441217651742821700768683010110691982153624633851825414922016667819933143985163647164251444568622735215510897620340740079553741248444195737530482042115316431490667049149361305751901330161253690043003498111263448392281377422211540263721635634699677664076205322343124004384317057346964966785672586452384960062440450774695536290129424693442203220666869170240039693340156397369665122360271327857511449176551688774216308500902739008838302421535370774718616883892521727416730751384268997221719978031328302205244146553843126288963614254081553021522727824295268356975864624409531627739470676219920310439822863095943982736547039477354490792778027171417970422095213528155409843809638671198828824515669901645846814743926477068715956160895885620836887678101006473601872538246411768037647871857774011106112733366019414243979995477225935976718346155440081385226766619191932195869936554879983367406900634079706362891288447446657890770464238830200561485076909709855262994310151094439471528234518509126031157953608302405140280835780944532456083001651506587991671892798683696669671467440772851601132045783481607908661923730390157508020238098782858747796956619494141650910880500283136402598038822255865059432933141647300096258334744132540115550277778814789713884234696911774051848703697497998450016158822454519551097697043390941169464296905185717736605280175992166215962170859043860017556316118443684944330605980374283434595228280676593918415142913517455870314938754024346250353465952938210474035367842092101979787993500854115012731598447345107217930995172220223721858976368299110835769034326624426085807523646719088302357561544379726936078248525632550919045864264465587760668310785478273269391107889257602559492417815922864666692357979950312835380697931096712789654008501415675411565151255455992358307528361985874768815057878926164295434558494863066131216429404150259419465272813)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [4605853704487807162360039684857310851459855755932018910180955624723458180805801257370652588560900657504170239,40242836246230733957379544970735873,570911791224741243513593725497487619,581483918932270104819259588799458493792998397327642815603175759664902545569210574657313257381633897396137208306861034136776968,309094812348911600032362415398987386214874222107280622347172928044326669425249316817339432591548313041516516616548619,10147000115141112476639020669046399798712585779595797619147292294441194098613287243011482692936414595133845779,4605889540951162282153592926458313202193859792601252547000998458569580719648538505426754821602404763560948160,5001558261382808100877363327425,993231446619751845880358378188631991999678004059400890392544015764223903468253113105802710537524405542821818380739,130748331338363032843182426627611339493559159170020692229764663824763146614850172390565338289679263696922194400,5449914949593446020860059475467725743961220681779157877732710351376776048384070356084084696166877189069976033,5890266683863539751089337087365726436594161159699467853490327408539065240593059439233528258364021320888463842,6770970152403727211547892311161727821860042115540087805005561522863643625011037605532415382758309584525439459,6917754063827091788290984848461061386071022274846857796924767208584406689080700633248896570157357628464935396,10000216203717747899895928131747066234501605620289027627228086608720431034543624215295001505537366551194350053,70296009878328331139870506248762604655318910290868450911432589403191993281032636386042919658864743662908001637453069922792,4676909069105394925903251599885962686954,368880972378460000182699468181652746732,8497327081323677926893024589673341575273418986416286322311119040368578032571841401984880628099820848509972796579885550,1037271317149845271987439278208832668927508096915863624650734764370060223641227737143015293614385066914487233262063,8581055893497394592510162964507087776301357817727336646181710550123149854153048009690033300873587607127063828206039547,1020401662421661032104065634904745287882181572126921837590202726277101331447718139800984260594487613688932588433919]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 69060388037748794770548234280580929309044166091770293043628015718051312021063348272356017105940595999655327884472979686956510489578038392850117876479117920428605166335216128920451355793606994799706268887166889864780345819605436878721415430625349338019284103602266503185384704355902938245429683012049559406472421740449803614685054919279032678361394083495680508992916084657577040402105150258747740858179087396002020214550218692578843181176085013037782180106464990452755516278976618376768231496007931297427750488483927830963239314580635669414857361274949433595463226620677895798030463984859795826251502190401400088086951186369991910517534897107284309158408653737258847433986472263105971443285788056898884652581424983144644949081332122485578766188776900620935394070404271408405604399801219210056269751190874104111537050159652961412882120821568021697380012191270096250455199881991914445442013626299905460514277902187888414404440788134150928661477420770857654898207152978599830332123017164107247685019834793397461474112624557408748860804172551654079646757851074003394379324871855796489867606316156021341504559644837857416509869729130330504413744286299521213988756088165911667446574916302378179189931640449681963182382702335105470104599507966709435834796131631847054369544907480247695828212713053703037488563370221725356896331372261163111979062526995273841787816019267631549504400936627353220540009200523850279857385712563719061568688651131882645158117169092692194353041018480439180414062324678128346807521024606619252087373980193164180420724992903852874542096611180604154925491331776014702103986935489466617616115150294875060441109534202877420350615007878032235103634794138748589938155066908534153396840363109560044136604161677374963250794204775191658865848137627366906334874343461099932255987923601156176165627937256559432778055863713049828004780709070523139965710214384129425423256269210432020403504134846417684886678136875485788486609837836312196195272709622429867394539297978563353318531264338190335873995784162627309706562910452525252605448355607204397621036956425356161854016640029327930517503040528760485681955609346213416687619868160301640208485770212365961017121850503226110755553109017019367749053904105209416967212738751298844828834892203485172187794883646931088105195590247352335264016225567223412914072682273517755004110332244417558918128237443906821503457809638990202692884153289239165988977861962660613743247290938839122555754972153413994957718649699610499005121240585195715852064084527034316657663639264257470133247372175404932239761151412220720825230563358543350335482605462071965728717819491663359056580988757186680744581183681380257586449624425692718937001796191230880706838743764807248272435580673724499386569768649181279927021194496873354827930148813100031893419316344831862496154374947424262576503735660405578013057039500912657071030784599804766036315510193349)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [8581055893350610681086798387763995239002024253516356486874940558179998925606255432208521100857882838733972985482424838,8663553843824311621937507627973670930406409957613893515835957297474186318092551892690801695067227497487124413901025802,4605853704487807186808450593846451000358781737161577291869038323673209173972610752629751505104630525336859317,309093609858368440517045793726691019948440809450349890748528195128276919476036407145637256715861334808039386157003455,2532094851959754264715639142209052835417627111017266305011942974490844524347690247337060407016349353374466490464779481792,8664785156664732860836255924719892955637152263677075720351100673607172012917479582239288616665218052863777912685441729,10000216203717747899895928131747066234501605620289027627228086608720431034543624215295001505537366551194350278,8414828679471043130889250708580856748234423245872833471938161075662278182161070265382276603655009957369797596674110151,1013791469146576943437305577126275749818286397122780411159109177029195348001936969842314105041752583602183298200266,2532094851959754264715639142209052835417627111017266372449660264629123881915625708003872648192628801412559429259281674955,8469006437991085541720145646890870972142534447168436652049566567415486045502298207972026160367864500283011960112526028,2532094851959754264715639142209052835417627111017266305010296666121258108078394515479184988354485939377808992676217991887,8664786058560177887703785337177918835450739302031885097842973744847518373591540058495762165926838519679124398963536595,309093609858368440517045793726691019948440809450349890748327229715207891090110808361293934159867062922177832248521428,37731153547164116274053441617027712396049903497357165402815852000661893573642351200025368456180349679160864649942,172635677713468772425578286917345399846528131988247637973655979655689391611727407456772228957981033407366422841470568699879600855,8139014636096281776402663274127532254324179692959016184512467345478287574822648078225949196365539606246039525286589144,10293784026564477053382113206345733362923565938902567611066497980161957162682950270727963880335462639073342170,2532094851959754264715639142209052835417627111017266305011942974490844524347690247337060569315243890622420894727085863645,33137962547702901688634509584595293132602013359131867451235207431580827022132741033292793844355457921920442004496694349247200,121244073073700176499067184837479491210898193854907335252996095674343738216339491345923181405590902851839832809,119647798036971086726986053494349238700103784622446211590874733842130439894581905919506448492626255373997814745,66674807898900740312290617541652744227423680044720260583526132494158131812947133056826975816676018055939115121730792829914,169926009055267282424221825867583986300855920995970630640055750980918262055110770411724259614284441767497466506573651944289711068,1037271317181201698377928537156636860855466316809566661612019857858660071054720823339537546849717351820289732883450,1037271317131926766569741918339625639937026803216529704608047142050169611740699955414715678280861198468536474907644,8497326630330056324184070004294282596965563371777597572012320426591237209736557410317079640483509999402264146158400511]
def s18 := Replay.carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 4184570632890326566636016224067340476252050550582353521417944163966403640816221816847952962021173628685335299262715818196355635579659115240953512261437192540152347322952135566918380976618268169503495718946910671865865137935805917085696813791254047461010439903664125039022451124877475275528179655188338712277027751071847408953995767191386522647497685720181920980712968957430789734955087129353176076049863937173581028369360826595489942950182185597581008552022982277988989064802949538443395466321186531955242517656791150841079030290427636594602158130496386968377050591087759416207861407434877009103360365889284932661795491014920057959960158083372183726011896132978391217550957179653256871037542226454257323708900648880460941878599470104651026068004002646269100025613431395802537783054271367276922202203317007560802770788741383866372650856283099115307478480167662647942252362528833352993045334695592399687726259375238313056248124419334667349294499058438039265772270964012894279896716214764382972782499450236260403169386879414209466281259538934659860136721557925619541045753219905176395550517418217721692429150813046934219179439004054572744715015322414588476191049182515506293351631620258220402184855050213231515197669557687280817293985124237859234791319537226002123194435685818719814456512622013971799911403248638445434104470188442885238087767450188059189805238145419090741314405413237059636671691602064663217952730036686203166116873809849782432733494643980026168369040911031303994017121347363214962200607857145759199253629528790472332191360686862525405715525583454764463704221850596191457447991701493319545844852611720366369389595007218122553920765042561899625521648577162864595303687071672743219515136130753841183539611504481607110882547193239244030674589238731584380426779760016273372539982588995075284645619247048474714247931182593933194849676458862421702425984381430309729928495931079143094625336857718266050970835633944569926837494942516302059499961574228479691851217797810502007887448602768698861888153212671537740256397918216560534612378866247697793299646418026112077070109978601694277556476790508324658553483149057204967431544331318368142056439205402668909167021588168735143284089635006598752751382462596894102828085121107018297828618499592948066078002205957388454082114499352429920965191556789343260944631162225833690089324332122930144174307268315967909478217163699974891501257995445032893162149206805040048416447613697531175537701533048530989973730701207948792757885819189888188552395333592468907802773377143665937305535151666466882148627267217569706252150762228444455587964316491286678891516576031906373915646731010711011860954441286117258388259706684245083174831651969211364657017202291978628395342330099938483983438831736278157438925389911961288397836793797626799689352138189245737683953556730520132306352899013158352780473140194541633953159199020000474626282939426779995249458365583021897757336225878241474297312667662923477209136835412979312897540754507094958094625114680592743865087680514988083111933758326614747027813)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [562238001036109272749028229967172628582267515321927732199268993447294797830452109720613977218557816190182]
def s19 := Replay.carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 231 s18 13312 (Replay.Compact.unpack 231 13312 895918969547136875115256708448569896901048752466419858179999741082643351555948594386358784760245067321871039388052522473271361415387190935669208175363736773268922255315269786643366435845359735895387245369362461983765715613874646842240415082701008252127881250538591531926935274408344346859874793768894795728277800160243866709423474578673403251449369941577217296681350738990692454689061417598595220546806461048674439424062478783959415783969915728721628195942061824774636408253910666208997722475662876330867145170322648473862766426493833613448926983754395480768481045122647731739811696009757791572386551619494815221463730211789792469737751786658376310005935720698885605748755454935642515929304273906867266171988294054920827783604206213719773162325213543537714930815929679196600328413735123352717316302009097094204163279605422756888340443759307092038842005726577650711346798896807488986779124871521964621138682591392455040239253271313140783283569328743619656280838628866902546900283627341208974130402589217291885665696690788053390285451861603215310222243483627277678739501328122482641121806442442795911716976657637755146558307647399009177493686380765002727166174664496271928739197577753965645191871042872472776503091600899278477476269646503243938926886954476915363181765165701848704356279766148176893875831484023619259821264659298250568554462162724239758643176)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503058265649200513484479732133461853693223228936060807088825456257925768 := by
  have h := step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))) 13542
  rw [show get s19 13542 = 3618503058265649200513484479732133461853693223228936060807088825456257925768 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503058265649200513484479732133461853693223228936060807088825456257925768)
    (b1 : f 1 = true)
    (b3 : f 3 = true)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b29 : f 29 = false)
    (b32 : f 32 = true)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b67 : f 67 = false)
    (b69 : f 69 = false)
    (b73 : f 73 = false)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b78 : f 78 = false)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503058265649200513484479732133461853693223228936060807088825456257925768 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503058265649200513484479732133461853693223228936060807088825456257925768 : Nat).testBit z.val → z.val=3 ∨ z.val=7 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=53 ∨ z.val=58 ∨ z.val=65 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=134 ∨ z.val=138 ∨ z.val=146 ∨ z.val=153 ∨ z.val=155 ∨ z.val=156 ∨ z.val=173 ∨ z.val=181 ∨ z.val=205 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b3,b4,b12,b13,b20,b22,b26,b29,b32,b49,b51,b61,b65,b67,b69,b73,b76,b77,b78,b86,b90,b102,b112,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have b20 : plus l z d 20 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j12.mpr trivial)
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
    exact eq.mpr (j13.mpr trivial)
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
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j8.mp (eq.mp a))
  have b69 : plus l z d 69 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 69 = true ↔ (∃ i,(z i).2.val=4 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 4 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j10.mp (eq.mp a))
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
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j11.mp (eq.mp a))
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
  exact block27 (plus l z d) result b1 b3 b4 b12 b13 b20 b22 b26 b29 b32 b49 b51 b61 b65 b67 b69 b73 b76 b77 b78 b86 b90 b102 b112 b113 b125
