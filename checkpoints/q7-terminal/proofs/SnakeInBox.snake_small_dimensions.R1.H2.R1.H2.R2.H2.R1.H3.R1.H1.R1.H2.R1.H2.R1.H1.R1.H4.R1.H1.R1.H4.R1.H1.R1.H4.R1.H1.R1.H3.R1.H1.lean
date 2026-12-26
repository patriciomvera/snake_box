import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4588025))) (.fork (.fork (leaf 4211067) (leaf 4440547)) (.fork (leaf 4489617) (leaf 101716973625397)))) (.fork (.fork (.fork (leaf 39729766433) (leaf 138003676356763)) (.fork (leaf 83022725570691) (leaf 85214231748627))) (.fork (.fork (leaf 16084282273381965851) (leaf 128108474212521)) (.fork (leaf 119307817394327) (leaf 56007327))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(monoC true 18 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (.fork (leaf 44562194537) (leaf 68723570810925))) (.fork (.fork (leaf 56628540203047) (leaf 4342095)) (.fork (leaf 4522485) (leaf 57842559)))) (.fork (.fork (.fork (leaf 130303738880045) (leaf 52615184480)) (.fork (leaf 131407143526599) (leaf 55597677))) (.fork (.fork (leaf 42548682827) (leaf 130306960629837)) (.fork (leaf 68727329300533) (leaf 1228109365533442170262822191216))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(monoC true 28 10 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (missingC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(monoC true 16 5 (by decide))⟩⟩,⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 470490374939) (.fork (leaf 97318524526761) (leaf 136903762043033))) (.fork (.fork (leaf 107211444477955) (leaf 1129071441495734758279360872520)) (.fork (leaf 16404059292234702979) (leaf 139104396091565)))) (.fork (.fork (.fork (leaf 86322065858587) (leaf 462973264647)) (.fork (leaf 792339658304644127970357018656) (leaf 54516201))) (.fork (.fork (leaf 132505178595529) (leaf 72018749857795)) (.fork (leaf 138005018271867) (leaf 130303738617901))))) :=
  ⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(incC true 21 42 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 10 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68727732019293) (.fork (leaf 125908377247941) (leaf 51004375112))) (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 52232641437727)) (.fork (leaf 41206341687) (leaf 4538759)))) (.fork (.fork (.fork (leaf 434381398715) (leaf 57236277)) (.fork (leaf 87421576536091) (leaf 1010224360840220446634527490072))) (.fork (.fork (leaf 56318661) (leaf 103915996946589)) (.fork (leaf 4391265) (leaf 113811198713999))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (missingC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(monoC true 25 6 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124806583574659) (.fork (leaf 4588029) (leaf 54225993848))) (.fork (.fork (leaf 55794309) (leaf 43433863667727)) (.fork (leaf 4407735) (leaf 53332555800657)))) (.fork (.fork (.fork (leaf 43219853397) (leaf 440421933773)) (.fork (leaf 4489677) (leaf 138005018599635))) (.fork (.fork (leaf 472101184289) (leaf 1074605100974805312646807699506)) (.fork (leaf 38118957065) (leaf 4473219))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 59 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(incC true 6 13 3 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 34636831121435) (.fork (leaf 4538825) (leaf 120409073868827))) (.fork (.fork (leaf 56728311) (leaf 4399639)) (.fork (leaf 125909316427875) (leaf 54860307)))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 1247920940039696207939779362936)) (.fork (leaf 139105066770555) (leaf 4407763))) (.fork (.fork (leaf 4391291) (leaf 688339999733990169691568619526)) (.fork (leaf 124807926014083) (leaf 85222285795459))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 22 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 452503003883) (.fork (leaf 4309257) (leaf 109412615250051))) (.fork (.fork (leaf 911196409186092210184163819568) (leaf 4489629)) (.fork (leaf 467537224469) (leaf 67627146567755)))) (.fork (.fork (.fork (leaf 119307817394325) (leaf 460020114175)) (.fork (leaf 673) (leaf 69823350956079))) (.fork (.fork (leaf 54139323) (leaf 44535523155985)) (.fork (leaf 140204444672183) (leaf 4522401))))) :=
  ⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel)),(incC true 19 38 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 89618989211651) (.fork (leaf 4506029) (leaf 113812943986823))) (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 455724622579)) (.fork (leaf 25840603766799) (leaf 42817151055)))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 53598585)) (.fork (leaf 1138971334737397541162416439372) (leaf 4506097))) (.fork (.fork (leaf 470893077275) (leaf 132503030833321)) (.fork (leaf 67626072629275) (leaf 107213323526147))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(incC true 16 32 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(monoC true 5 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69826438094895) (.fork (leaf 4243787) (leaf 4227393))) (.fork (.fork (leaf 4563499) (leaf 54696447)) (.fork (leaf 132505178579145) (leaf 4489723)))) (.fork (.fork (.fork (leaf 4374829) (leaf 1158785629363652716748094996564)) (.fork (leaf 51809779796) (leaf 4588005))) (.fork (.fork (leaf 55450203) (leaf 42145980485)) (.fork (leaf 110511187370119) (leaf 435992208065))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (bothC h 33 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(incC true 3 7 3 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57285435) (.fork (leaf 4407727) (leaf 119311441764505))) (.fork (.fork (leaf 4309357) (leaf 4456857)) (.fork (leaf 56367819) (leaf 124801751244899)))) (.fork (.fork (.fork (leaf 54352341) (leaf 4587983)) (.fork (leaf 62127843418129) (leaf 100616656707719))) (.fork (.fork (leaf 476933612333) (leaf 96214717030447)) (.fork (leaf 118211661586583) (leaf 15976165094388424707))))) :=
  ⟨⟨⟨(monoC true 25 9 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 128108608430249) (.fork (leaf 43756789853) (leaf 94018647187587))) (.fork (.fork (leaf 53926305) (leaf 139104664330421)) (.fork (leaf 861672762837928402911926779932) (leaf 52228882915343)))) (.fork (.fork (.fork (leaf 4440523) (leaf 112707257344075)) (.fork (leaf 48453926946) (leaf 129207851573347))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 450892194535)) (.fork (leaf 4374827) (leaf 4424185))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 13 26 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 4571561) (leaf 139105067229307))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 47832447049751)) (.fork (leaf 49796268086) (leaf 55531042021381)))) (.fork (.fork (.fork (leaf 4506083) (leaf 4538769)) (.fork (leaf 55220799) (leaf 134702591025205))) (.fork (.fork (leaf 138003407790235) (leaf 109411004637315)) (.fork (leaf 112706183635021) (leaf 4407791))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 57056031) (leaf 136905372803241))) (.fork (.fork (leaf 136901614280873) (leaf 871577491081897872010833952800)) (.fork (leaf 44964896879) (leaf 35738356211743)))) (.fork (.fork (.fork (leaf 4588021) (leaf 96210421899303)) (.fork (leaf 4440533) (leaf 69827243728991))) (.fork (.fork (leaf 55614063) (leaf 42682916941)) (.fork (leaf 53565813) (leaf 1138976170883397857448144502860))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bothC h 37 (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4424177) (.fork (leaf 88521357598865) (leaf 57465681))) (.fork (.fork (leaf 132503030849709) (leaf 67626206978075)) (.fork (leaf 107211712913411) (leaf 1129066605497276867736515969096)))) (.fork (.fork (.fork (leaf 69826438291535) (leaf 16480603444543774819)) (.fork (leaf 817101480593356629586108497930) (leaf 130307497500845))) (.fork (.fork (leaf 120407060602907) (leaf 56548065)) (.fork (leaf 4374801) (leaf 792339658304644129070137147440))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(monoC true 26 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(monoC true 21 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54663675) (.fork (leaf 4276601) (leaf 72022507954179))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4243837)) (.fork (leaf 51407077454) (leaf 4473317)))) (.fork (.fork (.fork (leaf 42334217707533) (leaf 623)) (.fork (leaf 92918464454791) (leaf 53205321))) (.fork (.fork (leaf 4358513) (leaf 1064685864255900868649226977326)) (.fork (leaf 1010214688548219814063071363096) (leaf 461496689413))))) :=
  ⟨⟨⟨(monoC true 11 3 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(monoC true 3 2 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(incC true 20 41 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42686259806) (.fork (leaf 113811198697607) (leaf 444985893593))) (.fork (.fork (leaf 44535388905489) (leaf 100617059377319)) (.fork (leaf 58203051) (leaf 4391295)))) (.fork (.fork (.fork (leaf 457201197817) (leaf 4522423)) (.fork (leaf 4587981) (leaf 69826975162455))) (.fork (.fork (leaf 136905641205941) (leaf 106113677861009)) (.fork (leaf 57662313) (leaf 575))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(incC true 9 19 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 140203907735727) (leaf 464852542219))) (.fork (.fork (leaf 48051224604) (leaf 54430859288579)) (.fork (leaf 990414902064898750246514917392) (leaf 137997233119323)))) (.fork (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 58384725)) (.fork (leaf 140204578660475) (leaf 95115071037453))) (.fork (.fork (leaf 4522451) (leaf 117111747322053)) (.fork (leaf 50601672770) (leaf 134706081079523))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 41 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 99516339658901) (.fork (leaf 1079557465668652625655670014100) (leaf 53332689936415))) (.fork (.fork (leaf 4972718) (leaf 53008689)) (.fork (leaf 53330676293663) (leaf 57105189)))) (.fork (.fork (.fork (leaf 131403384741935) (leaf 68727060930605)) (.fork (leaf 15940171481205268579) (leaf 56187573))) (.fork (.fork (leaf 138001260109979) (leaf 45636067449)) (.fork (leaf 113809185431687) (leaf 443643552467))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(monoC true 2 1 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(monoC true 24 9 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(monoC true 19 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (bothC h 59 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(incC true 8 16 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 124805644050563) (leaf 58022805))) (.fork (.fork (leaf 4235779) (leaf 96214716899371)) (.fork (leaf 4211071) (leaf 127007083520135)))) (.fork (.fork (.fork (leaf 53823291506) (leaf 641)) (.fork (leaf 69827109511271) (leaf 4588017))) (.fork (.fork (leaf 88521223381137) (leaf 57613155)) (.fork (leaf 132503030833297) (leaf 4432411))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 10 (by decide))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(monoC true 27 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4456905) (.fork (leaf 4342091) (leaf 120406926319643))) (.fork (.fork (leaf 464449839883) (leaf 4325697)) (.fork (leaf 129207986053219) (leaf 448207512287)))) (.fork (.fork (.fork (leaf 137997098901619) (leaf 4588027)) (.fork (leaf 1158785629363652716749034520660) (leaf 52212482138))) (.fork (.fork (leaf 110511187435657) (leaf 437334549187)) (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(incC true 11 22 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 44 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(incC true 4 8 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 76425118900227) (.fork (leaf 16516663028424859803) (leaf 4260169))) (.fork (.fork (leaf 138004481728715) (leaf 124801482776611)) (.fork (leaf 132505178595533) (leaf 58399683)))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 53332287348809)) (.fork (leaf 132506789388457) (leaf 655))) (.fork (.fork (leaf 112711552868493) (leaf 53959077)) (.fork (leaf 4211023) (leaf 1030033819615609698666218127392))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(monoC true 31 11 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(monoC true 7 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 473577759523) (.fork (leaf 99517816021045) (leaf 583))) (.fork (.fork (leaf 4210975) (leaf 88521223397517)) (.fork (leaf 56908557) (leaf 48856629288)))) (.fork (.fork (.fork (leaf 46734143692805) (leaf 133605897822307)) (.fork (leaf 55073325) (leaf 935920755438411884356153589818))) (.fork (.fork (leaf 4497955) (leaf 4424105)) (.fork (leaf 4555177) (leaf 841863304062539150880236142612))))) :=
  ⟨⟨⟨(incC true 28 56 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (missingC h 19 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204713140347) (.fork (leaf 4243835) (leaf 4473315))) (.fork (.fork (leaf 4506001) (leaf 101716973494325)) (.fork (leaf 593) (leaf 4276533)))) (.fork (.fork (.fork (leaf 138003407855771) (leaf 91818818592899)) (.fork (leaf 4342047) (leaf 1223161534459014884902752075886))) (.fork (.fork (leaf 4432411) (leaf 747768374289135386171611070478)) (.fork (leaf 85214231748619) (leaf 16079778123998781467))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 101716973658265) (.fork (leaf 871577492225609516479488393248) (leaf 665))) (.fork (.fork (leaf 35738356211759) (leaf 473846227747)) (.fork (leaf 1059748007188411278803332268172) (leaf 139105067245805)))) (.fork (.fork (.fork (leaf 66527500755017) (leaf 52883652708)) (.fork (leaf 455456154355) (leaf 635))) (.fork (.fork (leaf 437603017411) (leaf 68727329169461)) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(incC true 28 56 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 80823433846787) (.fork (leaf 1129071441495703231432567619656) (leaf 69826572574767))) (.fork (.fork (leaf 132507057627309) (leaf 86322065793051)) (.fork (leaf 56531679) (leaf 4309265)))) (.fork (.fork (.fork (leaf 792339658304644129070137081888) (leaf 54532587)) (.fork (leaf 114912858284177) (leaf 72019286728707))) (.fork (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068)) (.fork (leaf 4210967) (leaf 55401045))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 10 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(monoC true 15 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 24740152582149) (.fork (leaf 4522421) (leaf 69825364418591))) (.fork (.fork (leaf 615) (leaf 139103053652125)) (.fork (leaf 4571527) (leaf 114912724033613)))) (.fork (.fork (.fork (leaf 4309361) (leaf 68726792233005)) (.fork (leaf 16516627844052246619) (leaf 139100905971885))) (.fork (.fork (leaf 124801482793059) (leaf 5014110)) (.fork (leaf 54303183) (leaf 4407759))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53331750395977) (.fork (leaf 135805189939383) (leaf 99517413531813))) (.fork (.fork (leaf 58186665) (leaf 54494462076)) (.fork (leaf 4407703) (leaf 457066963705)))) (.fork (.fork (.fork (leaf 645) (leaf 53778831)) (.fork (leaf 4506061) (leaf 66528440279095))) (.fork (.fork (leaf 138005018599603) (leaf 57645927)) (.fork (leaf 68725718556749) (leaf 569))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 9 (by decide)),(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(incC true 17 35 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(monoC true 27 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4587977) (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107))) (.fork (.fork (leaf 46732801122309) (leaf 54876693)) (.fork (leaf 4210987) (leaf 132505178546321)))) (.fork (.fork (.fork (leaf 137997233119347) (leaf 48934106603603)) (.fork (leaf 1247920940039705215139034103928) (leaf 4489643))) (.fork (.fork (leaf 140204578857083) (leaf 124808194449539)) (.fork (leaf 98416693764227) (leaf 55253571))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(incC true 22 44 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(monoC true 12 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53332690001951) (.fork (leaf 40669405231) (leaf 965653078595662189055595044870))) (.fork (.fork (leaf 52822711) (leaf 35736342749201)) (.fork (leaf 121509793849421) (leaf 4522397)))) (.fork (.fork (.fork (leaf 57088803) (leaf 105015105675311)) (.fork (leaf 67627146567723) (leaf 16408510665058967587))) (.fork (.fork (leaf 56171187) (leaf 138001394393243)) (.fork (leaf 45501833335) (leaf 69823350956063))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel)),⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 1 2 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 443509318355) (.fork (leaf 1143928535060736335292688089166) (leaf 53331750412361))) (.fork (.fork (leaf 58006419) (leaf 107211175518211)) (.fork (leaf 4555181) (leaf 4440573)))) (.fork (.fork (.fork (leaf 69827243532351) (leaf 43432789811215)) (.fork (leaf 1084509830362490931464203714614) (leaf 639))) (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 4530727)) (.fork (leaf 106114751766673) (leaf 53332555767885))))) :=
  ⟨⟨⟨(incC true 8 16 4 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 29 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 16480616639220310139) (leaf 45631544647683))) (.fork (.fork (leaf 4407743) (leaf 46843117578)) (.fork (leaf 4260161) (leaf 448073278175)))) (.fork (.fork (.fork (leaf 114912724066449) (leaf 4391289)) (.fork (leaf 58384685) (leaf 130304007577645))) (.fork (.fork (leaf 65427317907539) (leaf 1158785629363639204299945443412)) (.fork (leaf 4358525) (leaf 121510330736837))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(incC true 11 22 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 51944013910) (.fork (leaf 629) (leaf 4210999))) (.fork (.fork (leaf 110512261111943) (leaf 53330676293649)) (.fork (leaf 67627683438675) (leaf 822024830477183337389646970892)))) (.fork (.fork (.fork (leaf 4456879) (leaf 138004616012003)) (.fork (leaf 4473241) (leaf 124802288115811))) (.fork (.fork (leaf 985462536780692576485103419406) (leaf 445254361817)) (.fork (leaf 114912858317001) (leaf 931005867666333555936184696888))))) :=
  ⟨⟨⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel)),(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62128917192777) (.fork (leaf 58383297) (leaf 140204578889919))) (.fork (.fork (leaf 85214231765019) (leaf 15971660945005240323)) (.fork (leaf 136905372803301) (leaf 55958169)))) (.fork (.fork (.fork (leaf 101717107974313) (leaf 653)) (.fork (leaf 111610833232003) (leaf 53942691))) (.fork (.fork (leaf 134705544077493) (leaf 653673446877058986333161201670)) (.fork (leaf 103915996995637) (leaf 4596271))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel)),⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel)),(monoC true 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel)),(monoC true 7 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 52231030431771) (.fork (leaf 56892171) (leaf 42336097181701))) (.fork (.fork (leaf 129207851311203) (leaf 990414901474535384244131266576)) (.fork (leaf 55056939) (leaf 137996964552795)))) (.fork (.fork (.fork (leaf 4456953) (leaf 1049843277800734667185996464168)) (.fork (leaf 1054795642494563965795006758954) (leaf 139105067163771))) (.fork (.fork (leaf 4596271) (leaf 61029942616163)) (.fork (leaf 4571537) (leaf 452368769771))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel)),⟨(monoC true 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),(incC true 14 28 4 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 103915996749877) (.fork (leaf 91819355463811) (leaf 911196409186092209084383756336))) (.fork (.fork (leaf 112707257376845) (leaf 96218475782191)) (.fork (leaf 53332287332425) (leaf 4210991)))) (.fork (.fork (.fork (leaf 85218258313243) (leaf 67627280851043)) (.fork (leaf 132506789159081) (leaf 56138415))) (.fork (.fork (leaf 136901614280857) (leaf 671)) (.fork (leaf 54122937) (leaf 53331750412365))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel)),(monoC true 19 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 8 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204444672231) (.fork (leaf 473980461859) (leaf 4440493))) (.fork (.fork (leaf 455590388467) (leaf 1084509830362490931463398277174)) (.fork (leaf 53332690051153) (leaf 5218380)))) (.fork (.fork (.fork (leaf 53582199) (leaf 1138976170883411369896696709196)) (.fork (leaf 4456945) (leaf 470758843163))) (.fork (.fork (leaf 89620063739907) (leaf 69826438291503)) (.fork (leaf 16476099295160590435) (leaf 139104127393965))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel)),⟨(incC true 28 56 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)) (by decide +kernel)),(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 5 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 87421577486363) (.fork (leaf 125909315919971) (leaf 792339655980340863884071403552))) (.fork (.fork (leaf 54680061) (leaf 4301323)) (.fork (leaf 4407803) (leaf 4309293)))) (.fork (.fork (.fork (leaf 4268551) (leaf 55433817)) (.fork (leaf 41877512257) (leaf 1178595087991454503742496538716))) (.fork (.fork (leaf 110510650499207) (leaf 435857973953)) (.fork (leaf 121510062301261) (leaf 4391281))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (bothC h 31 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57269049) (.fork (leaf 1064700371882249584611865968782) (leaf 119311441764553))) (.fork (.fork (leaf 812149115899509319876720771140) (leaf 56351433)) (.fork (leaf 124801348558915) (leaf 5218911)))) (.fork (.fork (.fork (leaf 54335955) (leaf 62128917192781)) (.fork (leaf 96218610196615) (leaf 476799378221))) (.fork (.fork (leaf 96218744414255) (leaf 136904835915977)) (.fork (leaf 55827081) (leaf 43488321625))))) :=
  ⟨⟨⟨(monoC true 25 8 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 9 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 8 (by decide)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 440690401997) (.fork (leaf 136905641074869) (leaf 472369652513))) (.fork (.fork (leaf 4522419) (leaf 38655893521)) (.fork (leaf 1168690358751333830316596461656) (leaf 52228882915351)))) (.fork (.fork (.fork (leaf 114912858317003) (leaf 132507191861423)) (.fork (leaf 54431396159491) (leaf 127008828055651))) (.fork (.fork (leaf 55024167) (leaf 4571563)) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052))))) :=
  ⟨⟨⟨(incC true 6 13 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 125907840344261) (.fork (leaf 61029808365607) (leaf 117110136316053))) (.fork (.fork (leaf 452771472107) (leaf 69825498701855)) (.fork (leaf 139103053717709) (leaf 4473223)))) (.fork (.fork (.fork (leaf 53002939) (leaf 121510062301381)) (.fork (leaf 467805692693) (leaf 66526963769417))) (.fork (.fork (leaf 62129722466349) (leaf 15935667331822084195)) (.fork (leaf 1010224360840251973481186525208) (leaf 138001260044443))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 14 28 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 2 4 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩,⟨(incC true 24 49 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4342113) (.fork (leaf 681) (leaf 62128917192783))) (.fork (.fork (leaf 124805778268291) (leaf 475322802985)) (.fork (leaf 4522493) (leaf 4235779)))) (.fork (.fork (.fork (leaf 55777923) (leaf 43085619283)) (.fork (leaf 53746059) (leaf 54428711542787))) (.fork (.fork (leaf 4424141) (leaf 138005152948451)) (.fork (leaf 40133315338245) (leaf 68725987057741))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 17 5 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 99513654485043) (.fork (leaf 136903761928345) (leaf 4440451))) (.fork (.fork (leaf 4473289) (leaf 4391243)) (.fork (leaf 102814740209691) (leaf 56711925)))) (.fork (.fork (.fork (leaf 47245819920) (leaf 4358465)) (.fork (leaf 133606032564323) (leaf 132505178579089))) (.fork (.fork (leaf 137997098901611) (leaf 1158778375661147563935220793428)) (.fork (leaf 66528037642343) (leaf 100615582834823))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42414448713) (.fork (leaf 110512261177481) (leaf 53401953))) (.fork (.fork (leaf 130305886822477) (leaf 66528306044981)) (.fork (leaf 4243789) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (leaf 757673105447744466510940487698) (leaf 80823165411331)) (.fork (leaf 16512158879041675419) (leaf 138004481728683))) (.fork (.fork (leaf 56498907) (leaf 4227345)) (.fork (leaf 140200551833775) (leaf 124802288148579))))) :=
  ⟨⟨⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 133) (.fork (leaf 131405532487823) (leaf 54483429))) (.fork (.fork (leaf 114912858316945) (leaf 931005867666333557036501631032)) (.fork (leaf 62128917192721) (leaf 478410187567)))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 131403384971311)) (.fork (leaf 66526963769431) (leaf 747768376060085868192602603534))) (.fork (.fork (leaf 136904835899593) (leaf 55990941)) (.fork (leaf 106115288703145) (leaf 871577492225609515379708264480))))) :=
  ⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 35738221977645) (.fork (leaf 112711552966797) (leaf 57826173))) (.fork (.fork (leaf 134702322573365) (leaf 134702322065461)) (.fork (leaf 4587993) (leaf 91818415939715)))) (.fork (.fork (.fork (leaf 121506840682651) (leaf 466194883345)) (.fork (leaf 1193447346517305449837751713954) (leaf 4424081))) (.fork (.fork (leaf 95110776053773) (leaf 139105066262651)) (.fork (leaf 4522489) (leaf 4456873))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384765) (.fork (leaf 1138976170883411369896294056012) (leaf 64328208916533))) (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051)) (.fork (leaf 97318524526737) (leaf 4276531)))) (.fork (.fork (.fork (leaf 89619526868995) (leaf 1129071441200555326253214793800)) (.fork (leaf 62129856700463) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 102814874558491) (leaf 463107498759)) (.fork (leaf 4342033) (leaf 1104319288916514748262167855166))))) :=
  ⟨⟨⟨(endC h 61 true (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 792339658304644129070137147424) (.fork (leaf 4260217) (leaf 58384657))) (.fork (.fork (leaf 72020360470531) (leaf 65427317923927)) (.fork (leaf 138004481400955) (leaf 4243757)))) (.fork (.fork (.fork (leaf 4440549) (leaf 55417431)) (.fork (leaf 69825364353055) (leaf 41743278143))) (.fork (.fork (leaf 767577834835439091427274178582) (leaf 84122371432583)) (.fork (leaf 53188935) (leaf 130306960662733))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4334095) (.fork (leaf 57252663) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 120406925860891) (leaf 901291679798411096616602468428)) (.fork (leaf 16512123694669062235) (leaf 1010224359954776731096469012504)))) (.fork (.fork (.fork (leaf 56335047) (leaf 124801751228515)) (.fork (leaf 5014111) (leaf 54319569))) (.fork (.fork (leaf 125906229502117) (leaf 476665144109)) (.fork (leaf 96218744414351) (leaf 54628696190))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),⟨(monoC true 25 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132506789404873) (.fork (leaf 55810695) (leaf 440556167885))) (.fork (.fork (leaf 29140078338053) (leaf 4538829)) (.fork (leaf 66528440148023) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 472235418401)) (.fork (leaf 4440499) (leaf 38521659407))) (.fork (.fork (leaf 4505987) (leaf 1134023806189564056888371396682)) (.fork (leaf 140203907735759) (leaf 4407707))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel)),⟨(monoC true 17 7 (by decide)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 114909770817673) (.fork (leaf 54893079) (leaf 137997233119339))) (.fork (.fork (leaf 4211027) (leaf 4506027)) (.fork (leaf 4243797) (leaf 140204578791547)))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 128108474425541)) (.fork (leaf 116008879808643) (leaf 452637237995))) (.fork (.fork (leaf 134702322327605) (leaf 69825498701903)) (.fork (leaf 4972590) (leaf 4407687))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)) (by decide +kernel)),⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53328528793617) (.fork (leaf 911196409186092210184164016176) (leaf 4538781))) (.fork (.fork (leaf 467671458581) (leaf 16404006515675783203)) (.fork (leaf 48933703852041) (leaf 460154348287)))) (.fork (.fork (.fork (leaf 138001528610971) (leaf 4292961)) (.fork (leaf 679) (leaf 96216999387271))) (.fork (.fork (leaf 54155709) (leaf 1143923699357457876775989264462)) (.fork (leaf 136905775440055) (leaf 4571565))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 24 49 8 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 8 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4465183) (.fork (leaf 945862961526514563876414799934) (leaf 118210990497927))) (.fork (.fork (leaf 53689057392) (leaf 455858856691)) (.fork (leaf 43433863553039) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (leaf 42951385169) (leaf 1138976170883411369896697168012)) (.fork (leaf 4555249) (leaf 68725987057749))) (.fork (.fork (leaf 16476112489837125755) (leaf 102814740275227)) (.fork (leaf 56695539) (leaf 4292929))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54712833) (.fork (leaf 137997233135739) (leaf 4391293))) (.fork (.fork (leaf 135805324288227) (leaf 4440541)) (.fork (leaf 92919001391241) (leaf 53385567)))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 53332555735117)) (.fork (leaf 138004750229731) (leaf 4522393))) (.fork (.fork (leaf 124801482776643) (leaf 931005867666333557035696324664)) (.fork (leaf 127004935774343) (leaf 478275953455))))) :=
  ⟨⟨⟨(monoC true 11 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 7147429601283) (.fork (leaf 132506789388489) (leaf 55974555))) (.fork (.fork (leaf 101717107974297) (leaf 43891023967)) (.fork (leaf 95118293082253) (leaf 1238016210762704572061983604852)))) (.fork (.fork (.fork (leaf 57809787) (leaf 861672761804897222335639683100)) (.fork (leaf 39058595863) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 708149458509379421723259224078) (leaf 4506059)) (.fork (leaf 140203773255855) (leaf 466060649233))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 28 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 133605898084451) (.fork (leaf 990405230067978467210733617168) (leaf 451026428647))) (.fork (.fork (leaf 4473337) (leaf 1049828770395719859609753681960)) (.fork (leaf 58384753) (leaf 4407723)))) (.fork (.fork (.fork (leaf 139105067032699) (leaf 4358523)) (.fork (leaf 124807791796355) (leaf 65427989127267))) (.fork (.fork (leaf 50064736314) (leaf 4588003)) (.fork (leaf 85222151577731) (leaf 55237185))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 55 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 109411541508227) (.fork (leaf 911196409186092210183895384112) (leaf 4440477))) (.fork (.fork (leaf 57072417) (leaf 66526963769429)) (.fork (leaf 136904835670185) (leaf 56154801)))) (.fork (.fork (.fork (leaf 45099130993) (leaf 35738356146207)) (.fork (leaf 443375084243) (leaf 4489633))) (.fork (.fork (leaf 57990033) (leaf 4489645)) (.fork (leaf 1257824460501553204927940493436) (leaf 4522453))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 29 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53286355050) (.fork (leaf 55630449) (leaf 1138976170440675999679115264076))) (.fork (.fork (leaf 4489713) (leaf 97318390276241)) (.fork (leaf 119311307448473) (leaf 107212249784323)))) (.fork (.fork (.fork (leaf 4211019) (leaf 87421577420827)) (.fork (leaf 14844950634499) (leaf 127008827564131))) (.fork (.fork (leaf 46574649350) (leaf 447939044063)) (.fork (leaf 4440571) (leaf 4358445))))) :=
  ⟨⟨⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),⟨(monoC true 16 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 2 (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4292989) (.fork (leaf 42334217674757) (leaf 625))) (.fork (.fork (leaf 767577834835439091427274276902) (leaf 92919001325703)) (.fork (leaf 130306155323469) (leaf 67627817787491)))) (.fork (.fork (.fork (leaf 53332287299657) (leaf 461630923525)) (.fork (leaf 673482905652448238364382052364) (leaf 445120127705))) (.fork (.fork (leaf 53331750395921) (leaf 58219437)) (.fork (leaf 140204578889967) (leaf 649))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 85221748859011) (.fork (leaf 139104664461493) (leaf 861672762837914890463374573596))) (.fork (.fork (leaf 577) (leaf 4563499)) (.fork (leaf 34636696870927) (leaf 112706183602251)))) (.fork (.fork (.fork (leaf 4522395) (leaf 56875785)) (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888))) (.fork (.fork (leaf 55040553) (leaf 137996964618331)) (.fork (leaf 1247920940039705221737177874552) (leaf 1049843277800703140339202981928))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384737) (.fork (leaf 138005018534011) (leaf 68727732084829))) (.fork (.fork (leaf 65427854876743) (leaf 117110136348821)) (.fork (leaf 4440501) (leaf 121510330736797)))) (.fork (.fork (.fork (leaf 112707257475149) (leaf 1064700371882249584611597336622)) (.fork (leaf 86322064891931) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 106115557138605) (leaf 4366867)) (.fork (leaf 443777786579) (leaf 53331750412305))))) :=
  ⟨⟨⟨(endC h 47 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124806046703747) (.fork (leaf 58039191) (leaf 4268551))) (.fork (.fork (leaf 119311441272983) (leaf 643)) (.fork (leaf 53762445) (leaf 4440525)))) (.fork (.fork (.fork (leaf 57629541) (leaf 4465183)) (.fork (leaf 4506057) (leaf 140203907735783))) (.fork (.fork (leaf 120406926254107) (leaf 464584073995)) (.fork (leaf 47380054034) (leaf 4374849))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)),⟨(monoC true 29 11 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 6 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 27 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 125909316690019) (.fork (leaf 54843921) (leaf 737863646672391243276268879882))) (.fork (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522)) (.fork (leaf 58384705) (leaf 1158785629363652716749034913876)))) (.fork (.fork (.fork (leaf 62129454243913) (leaf 118207768879239)) (.fork (leaf 633) (leaf 110512261243017))) (.fork (.fork (leaf 437468783299) (leaf 66528305913909)) (.fork (leaf 1228113899115955198962762645616) (leaf 57432909))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),⟨(monoC true 12 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,⟨(endC h 31 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 4 8 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 99517815234611) (.fork (leaf 119311441666201) (leaf 89619258433539))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071)) (.fork (leaf 16408563441617887363) (leaf 132507057823917)))) (.fork (.fork (.fork (leaf 87421711769627) (leaf 56515293)) (.fork (leaf 4260113) (leaf 4407695))) (.fork (.fork (leaf 54499815) (leaf 931005867666333557036501762104)) (.fork (leaf 7129) (leaf 136904835899561))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (.fork (leaf 53975463) (leaf 4473333))) (.fork (.fork (leaf 473711993635) (leaf 44535120011273)) (.fork (leaf 103916265447477) (leaf 4243805)))) (.fork (.fork (.fork (leaf 138003542139035) (leaf 56924943)) (.fork (leaf 49259331630) (leaf 4407779))) (.fork (.fork (leaf 4456849) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (leaf 4473257))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(monoC true 7 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 28 56 9 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,⟨(carry (missingC h 22 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4588025))) (.fork (.fork (leaf 4211067) (leaf 4440547)) (.fork (leaf 4489617) (leaf 101716973625397)))) (.fork (.fork (.fork (leaf 39729766433) (leaf 138003676356763)) (.fork (leaf 83022725570691) (leaf 85214231748627))) (.fork (.fork (leaf 16084282273381965851) (leaf 128108474212521)) (.fork (leaf 119307817394327) (leaf 56007327))))) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (.fork (leaf 44562194537) (leaf 68723570810925))) (.fork (.fork (leaf 56628540203047) (leaf 4342095)) (.fork (leaf 4522485) (leaf 57842559)))) (.fork (.fork (.fork (leaf 130303738880045) (leaf 52615184480)) (.fork (leaf 131407143526599) (leaf 55597677))) (.fork (.fork (leaf 42548682827) (leaf 130306960629837)) (.fork (leaf 68727329300533) (leaf 1228109365533442170262822191216)))))) (.fork (.fork (.fork (.fork (leaf 470490374939) (.fork (leaf 97318524526761) (leaf 136903762043033))) (.fork (.fork (leaf 107211444477955) (leaf 1129071441495734758279360872520)) (.fork (leaf 16404059292234702979) (leaf 139104396091565)))) (.fork (.fork (.fork (leaf 86322065858587) (leaf 462973264647)) (.fork (leaf 792339658304644127970357018656) (leaf 54516201))) (.fork (.fork (leaf 132505178595529) (leaf 72018749857795)) (.fork (leaf 138005018271867) (leaf 130303738617901))))) (.fork (.fork (.fork (leaf 68727732019293) (.fork (leaf 125908377247941) (leaf 51004375112))) (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 52232641437727)) (.fork (leaf 41206341687) (leaf 4538759)))) (.fork (.fork (.fork (leaf 434381398715) (leaf 57236277)) (.fork (leaf 87421576536091) (leaf 1010224360840220446634527490072))) (.fork (.fork (leaf 56318661) (leaf 103915996946589)) (.fork (leaf 4391265) (leaf 113811198713999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124806583574659) (.fork (leaf 4588029) (leaf 54225993848))) (.fork (.fork (leaf 55794309) (leaf 43433863667727)) (.fork (leaf 4407735) (leaf 53332555800657)))) (.fork (.fork (.fork (leaf 43219853397) (leaf 440421933773)) (.fork (leaf 4489677) (leaf 138005018599635))) (.fork (.fork (leaf 472101184289) (leaf 1074605100974805312646807699506)) (.fork (leaf 38118957065) (leaf 4473219))))) (.fork (.fork (.fork (leaf 34636831121435) (.fork (leaf 4538825) (leaf 120409073868827))) (.fork (.fork (leaf 56728311) (leaf 4399639)) (.fork (leaf 125909316427875) (leaf 54860307)))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 1247920940039696207939779362936)) (.fork (leaf 139105066770555) (leaf 4407763))) (.fork (.fork (leaf 4391291) (leaf 688339999733990169691568619526)) (.fork (leaf 124807926014083) (leaf 85222285795459)))))) (.fork (.fork (.fork (.fork (leaf 452503003883) (.fork (leaf 4309257) (leaf 109412615250051))) (.fork (.fork (leaf 911196409186092210184163819568) (leaf 4489629)) (.fork (leaf 467537224469) (leaf 67627146567755)))) (.fork (.fork (.fork (leaf 119307817394325) (leaf 460020114175)) (.fork (leaf 673) (leaf 69823350956079))) (.fork (.fork (leaf 54139323) (leaf 44535523155985)) (.fork (leaf 140204444672183) (leaf 4522401))))) (.fork (.fork (.fork (leaf 89618989211651) (.fork (leaf 4506029) (leaf 113812943986823))) (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 455724622579)) (.fork (leaf 25840603766799) (leaf 42817151055)))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 53598585)) (.fork (leaf 1138971334737397541162416439372) (leaf 4506097))) (.fork (.fork (leaf 470893077275) (leaf 132503030833321)) (.fork (leaf 67626072629275) (leaf 107213323526147)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826438094895) (.fork (leaf 4243787) (leaf 4227393))) (.fork (.fork (leaf 4563499) (leaf 54696447)) (.fork (leaf 132505178579145) (leaf 4489723)))) (.fork (.fork (.fork (leaf 4374829) (leaf 1158785629363652716748094996564)) (.fork (leaf 51809779796) (leaf 4588005))) (.fork (.fork (leaf 55450203) (leaf 42145980485)) (.fork (leaf 110511187370119) (leaf 435992208065))))) (.fork (.fork (.fork (leaf 57285435) (.fork (leaf 4407727) (leaf 119311441764505))) (.fork (.fork (leaf 4309357) (leaf 4456857)) (.fork (leaf 56367819) (leaf 124801751244899)))) (.fork (.fork (.fork (leaf 54352341) (leaf 4587983)) (.fork (leaf 62127843418129) (leaf 100616656707719))) (.fork (.fork (leaf 476933612333) (leaf 96214717030447)) (.fork (leaf 118211661586583) (leaf 15976165094388424707)))))) (.fork (.fork (.fork (.fork (leaf 128108608430249) (.fork (leaf 43756789853) (leaf 94018647187587))) (.fork (.fork (leaf 53926305) (leaf 139104664330421)) (.fork (leaf 861672762837928402911926779932) (leaf 52228882915343)))) (.fork (.fork (.fork (leaf 4440523) (leaf 112707257344075)) (.fork (leaf 48453926946) (leaf 129207851573347))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 450892194535)) (.fork (leaf 4374827) (leaf 4424185))))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 4571561) (leaf 139105067229307))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 47832447049751)) (.fork (leaf 49796268086) (leaf 55531042021381)))) (.fork (.fork (.fork (leaf 4506083) (leaf 4538769)) (.fork (leaf 55220799) (leaf 134702591025205))) (.fork (.fork (leaf 138003407790235) (leaf 109411004637315)) (.fork (leaf 112706183635021) (leaf 4407791))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 57056031) (leaf 136905372803241))) (.fork (.fork (leaf 136901614280873) (leaf 871577491081897872010833952800)) (.fork (leaf 44964896879) (leaf 35738356211743)))) (.fork (.fork (.fork (leaf 4588021) (leaf 96210421899303)) (.fork (leaf 4440533) (leaf 69827243728991))) (.fork (.fork (leaf 55614063) (leaf 42682916941)) (.fork (leaf 53565813) (leaf 1138976170883397857448144502860))))) (.fork (.fork (.fork (leaf 4424177) (.fork (leaf 88521357598865) (leaf 57465681))) (.fork (.fork (leaf 132503030849709) (leaf 67626206978075)) (.fork (leaf 107211712913411) (leaf 1129066605497276867736515969096)))) (.fork (.fork (.fork (leaf 69826438291535) (leaf 16480603444543774819)) (.fork (leaf 817101480593356629586108497930) (leaf 130307497500845))) (.fork (.fork (leaf 120407060602907) (leaf 56548065)) (.fork (leaf 4374801) (leaf 792339658304644129070137147440)))))) (.fork (.fork (.fork (.fork (leaf 54663675) (.fork (leaf 4276601) (leaf 72022507954179))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4243837)) (.fork (leaf 51407077454) (leaf 4473317)))) (.fork (.fork (.fork (leaf 42334217707533) (leaf 623)) (.fork (leaf 92918464454791) (leaf 53205321))) (.fork (.fork (leaf 4358513) (leaf 1064685864255900868649226977326)) (.fork (leaf 1010214688548219814063071363096) (leaf 461496689413))))) (.fork (.fork (.fork (leaf 42686259806) (.fork (leaf 113811198697607) (leaf 444985893593))) (.fork (.fork (leaf 44535388905489) (leaf 100617059377319)) (.fork (leaf 58203051) (leaf 4391295)))) (.fork (.fork (.fork (leaf 457201197817) (leaf 4522423)) (.fork (leaf 4587981) (leaf 69826975162455))) (.fork (.fork (leaf 136905641205941) (leaf 106113677861009)) (.fork (leaf 57662313) (leaf 575))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 140203907735727) (leaf 464852542219))) (.fork (.fork (leaf 48051224604) (leaf 54430859288579)) (.fork (leaf 990414902064898750246514917392) (leaf 137997233119323)))) (.fork (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 58384725)) (.fork (leaf 140204578660475) (leaf 95115071037453))) (.fork (.fork (leaf 4522451) (leaf 117111747322053)) (.fork (leaf 50601672770) (leaf 134706081079523))))) (.fork (.fork (.fork (leaf 99516339658901) (.fork (leaf 1079557465668652625655670014100) (leaf 53332689936415))) (.fork (.fork (leaf 4972718) (leaf 53008689)) (.fork (leaf 53330676293663) (leaf 57105189)))) (.fork (.fork (.fork (leaf 131403384741935) (leaf 68727060930605)) (.fork (leaf 15940171481205268579) (leaf 56187573))) (.fork (.fork (leaf 138001260109979) (leaf 45636067449)) (.fork (leaf 113809185431687) (leaf 443643552467)))))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 124805644050563) (leaf 58022805))) (.fork (.fork (leaf 4235779) (leaf 96214716899371)) (.fork (leaf 4211071) (leaf 127007083520135)))) (.fork (.fork (.fork (leaf 53823291506) (leaf 641)) (.fork (leaf 69827109511271) (leaf 4588017))) (.fork (.fork (leaf 88521223381137) (leaf 57613155)) (.fork (leaf 132503030833297) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4456905) (.fork (leaf 4342091) (leaf 120406926319643))) (.fork (.fork (leaf 464449839883) (leaf 4325697)) (.fork (leaf 129207986053219) (leaf 448207512287)))) (.fork (.fork (.fork (leaf 137997098901619) (leaf 4588027)) (.fork (leaf 1158785629363652716749034520660) (leaf 52212482138))) (.fork (.fork (leaf 110511187435657) (leaf 437334549187)) (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072))))))) (.fork (.fork (.fork (.fork (.fork (leaf 76425118900227) (.fork (leaf 16516663028424859803) (leaf 4260169))) (.fork (.fork (leaf 138004481728715) (leaf 124801482776611)) (.fork (leaf 132505178595533) (leaf 58399683)))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 53332287348809)) (.fork (leaf 132506789388457) (leaf 655))) (.fork (.fork (leaf 112711552868493) (leaf 53959077)) (.fork (leaf 4211023) (leaf 1030033819615609698666218127392))))) (.fork (.fork (.fork (leaf 473577759523) (.fork (leaf 99517816021045) (leaf 583))) (.fork (.fork (leaf 4210975) (leaf 88521223397517)) (.fork (leaf 56908557) (leaf 48856629288)))) (.fork (.fork (.fork (leaf 46734143692805) (leaf 133605897822307)) (.fork (leaf 55073325) (leaf 935920755438411884356153589818))) (.fork (.fork (leaf 4497955) (leaf 4424105)) (.fork (leaf 4555177) (leaf 841863304062539150880236142612)))))) (.fork (.fork (.fork (.fork (leaf 140204713140347) (.fork (leaf 4243835) (leaf 4473315))) (.fork (.fork (leaf 4506001) (leaf 101716973494325)) (.fork (leaf 593) (leaf 4276533)))) (.fork (.fork (.fork (leaf 138003407855771) (leaf 91818818592899)) (.fork (leaf 4342047) (leaf 1223161534459014884902752075886))) (.fork (.fork (leaf 4432411) (leaf 747768374289135386171611070478)) (.fork (leaf 85214231748619) (leaf 16079778123998781467))))) (.fork (.fork (.fork (leaf 101716973658265) (.fork (leaf 871577492225609516479488393248) (leaf 665))) (.fork (.fork (leaf 35738356211759) (leaf 473846227747)) (.fork (leaf 1059748007188411278803332268172) (leaf 139105067245805)))) (.fork (.fork (.fork (leaf 66527500755017) (leaf 52883652708)) (.fork (leaf 455456154355) (leaf 635))) (.fork (.fork (leaf 437603017411) (leaf 68727329169461)) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 80823433846787) (.fork (leaf 1129071441495703231432567619656) (leaf 69826572574767))) (.fork (.fork (leaf 132507057627309) (leaf 86322065793051)) (.fork (leaf 56531679) (leaf 4309265)))) (.fork (.fork (.fork (leaf 792339658304644129070137081888) (leaf 54532587)) (.fork (leaf 114912858284177) (leaf 72019286728707))) (.fork (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068)) (.fork (leaf 4210967) (leaf 55401045))))) (.fork (.fork (.fork (leaf 24740152582149) (.fork (leaf 4522421) (leaf 69825364418591))) (.fork (.fork (leaf 615) (leaf 139103053652125)) (.fork (leaf 4571527) (leaf 114912724033613)))) (.fork (.fork (.fork (leaf 4309361) (leaf 68726792233005)) (.fork (leaf 16516627844052246619) (leaf 139100905971885))) (.fork (.fork (leaf 124801482793059) (leaf 5014110)) (.fork (leaf 54303183) (leaf 4407759)))))) (.fork (.fork (.fork (.fork (leaf 53331750395977) (.fork (leaf 135805189939383) (leaf 99517413531813))) (.fork (.fork (leaf 58186665) (leaf 54494462076)) (.fork (leaf 4407703) (leaf 457066963705)))) (.fork (.fork (.fork (leaf 645) (leaf 53778831)) (.fork (leaf 4506061) (leaf 66528440279095))) (.fork (.fork (leaf 138005018599603) (leaf 57645927)) (.fork (leaf 68725718556749) (leaf 569))))) (.fork (.fork (.fork (leaf 4587977) (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107))) (.fork (.fork (leaf 46732801122309) (leaf 54876693)) (.fork (leaf 4210987) (leaf 132505178546321)))) (.fork (.fork (.fork (leaf 137997233119347) (leaf 48934106603603)) (.fork (leaf 1247920940039705215139034103928) (leaf 4489643))) (.fork (.fork (leaf 140204578857083) (leaf 124808194449539)) (.fork (leaf 98416693764227) (leaf 55253571))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332690001951) (.fork (leaf 40669405231) (leaf 965653078595662189055595044870))) (.fork (.fork (leaf 52822711) (leaf 35736342749201)) (.fork (leaf 121509793849421) (leaf 4522397)))) (.fork (.fork (.fork (leaf 57088803) (leaf 105015105675311)) (.fork (leaf 67627146567723) (leaf 16408510665058967587))) (.fork (.fork (leaf 56171187) (leaf 138001394393243)) (.fork (leaf 45501833335) (leaf 69823350956063))))) (.fork (.fork (.fork (leaf 443509318355) (.fork (leaf 1143928535060736335292688089166) (leaf 53331750412361))) (.fork (.fork (leaf 58006419) (leaf 107211175518211)) (.fork (leaf 4555181) (leaf 4440573)))) (.fork (.fork (.fork (leaf 69827243532351) (leaf 43432789811215)) (.fork (leaf 1084509830362490931464203714614) (leaf 639))) (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 4530727)) (.fork (leaf 106114751766673) (leaf 53332555767885)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 16480616639220310139) (leaf 45631544647683))) (.fork (.fork (leaf 4407743) (leaf 46843117578)) (.fork (leaf 4260161) (leaf 448073278175)))) (.fork (.fork (.fork (leaf 114912724066449) (leaf 4391289)) (.fork (leaf 58384685) (leaf 130304007577645))) (.fork (.fork (leaf 65427317907539) (leaf 1158785629363639204299945443412)) (.fork (leaf 4358525) (leaf 121510330736837))))) (.fork (.fork (.fork (leaf 51944013910) (.fork (leaf 629) (leaf 4210999))) (.fork (.fork (leaf 110512261111943) (leaf 53330676293649)) (.fork (leaf 67627683438675) (leaf 822024830477183337389646970892)))) (.fork (.fork (.fork (leaf 4456879) (leaf 138004616012003)) (.fork (leaf 4473241) (leaf 124802288115811))) (.fork (.fork (leaf 985462536780692576485103419406) (leaf 445254361817)) (.fork (leaf 114912858317001) (leaf 931005867666333555936184696888)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62128917192777) (.fork (leaf 58383297) (leaf 140204578889919))) (.fork (.fork (leaf 85214231765019) (leaf 15971660945005240323)) (.fork (leaf 136905372803301) (leaf 55958169)))) (.fork (.fork (.fork (leaf 101717107974313) (leaf 653)) (.fork (leaf 111610833232003) (leaf 53942691))) (.fork (.fork (leaf 134705544077493) (leaf 653673446877058986333161201670)) (.fork (leaf 103915996995637) (leaf 4596271))))) (.fork (.fork (.fork (leaf 52231030431771) (.fork (leaf 56892171) (leaf 42336097181701))) (.fork (.fork (leaf 129207851311203) (leaf 990414901474535384244131266576)) (.fork (leaf 55056939) (leaf 137996964552795)))) (.fork (.fork (.fork (leaf 4456953) (leaf 1049843277800734667185996464168)) (.fork (leaf 1054795642494563965795006758954) (leaf 139105067163771))) (.fork (.fork (leaf 4596271) (leaf 61029942616163)) (.fork (leaf 4571537) (leaf 452368769771)))))) (.fork (.fork (.fork (.fork (leaf 103915996749877) (.fork (leaf 91819355463811) (leaf 911196409186092209084383756336))) (.fork (.fork (leaf 112707257376845) (leaf 96218475782191)) (.fork (leaf 53332287332425) (leaf 4210991)))) (.fork (.fork (.fork (leaf 85218258313243) (leaf 67627280851043)) (.fork (leaf 132506789159081) (leaf 56138415))) (.fork (.fork (leaf 136901614280857) (leaf 671)) (.fork (leaf 54122937) (leaf 53331750412365))))) (.fork (.fork (.fork (leaf 140204444672231) (.fork (leaf 473980461859) (leaf 4440493))) (.fork (.fork (leaf 455590388467) (leaf 1084509830362490931463398277174)) (.fork (leaf 53332690051153) (leaf 5218380)))) (.fork (.fork (.fork (leaf 53582199) (leaf 1138976170883411369896696709196)) (.fork (leaf 4456945) (leaf 470758843163))) (.fork (.fork (leaf 89620063739907) (leaf 69826438291503)) (.fork (leaf 16476099295160590435) (leaf 139104127393965))))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421577486363) (.fork (leaf 125909315919971) (leaf 792339655980340863884071403552))) (.fork (.fork (leaf 54680061) (leaf 4301323)) (.fork (leaf 4407803) (leaf 4309293)))) (.fork (.fork (.fork (leaf 4268551) (leaf 55433817)) (.fork (leaf 41877512257) (leaf 1178595087991454503742496538716))) (.fork (.fork (leaf 110510650499207) (leaf 435857973953)) (.fork (leaf 121510062301261) (leaf 4391281))))) (.fork (.fork (.fork (leaf 57269049) (.fork (leaf 1064700371882249584611865968782) (leaf 119311441764553))) (.fork (.fork (leaf 812149115899509319876720771140) (leaf 56351433)) (.fork (leaf 124801348558915) (leaf 5218911)))) (.fork (.fork (.fork (leaf 54335955) (leaf 62128917192781)) (.fork (leaf 96218610196615) (leaf 476799378221))) (.fork (.fork (leaf 96218744414255) (leaf 136904835915977)) (.fork (leaf 55827081) (leaf 43488321625)))))) (.fork (.fork (.fork (.fork (leaf 440690401997) (.fork (leaf 136905641074869) (leaf 472369652513))) (.fork (.fork (leaf 4522419) (leaf 38655893521)) (.fork (leaf 1168690358751333830316596461656) (leaf 52228882915351)))) (.fork (.fork (.fork (leaf 114912858317003) (leaf 132507191861423)) (.fork (leaf 54431396159491) (leaf 127008828055651))) (.fork (.fork (leaf 55024167) (leaf 4571563)) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052))))) (.fork (.fork (.fork (leaf 125907840344261) (.fork (leaf 61029808365607) (leaf 117110136316053))) (.fork (.fork (leaf 452771472107) (leaf 69825498701855)) (.fork (leaf 139103053717709) (leaf 4473223)))) (.fork (.fork (.fork (leaf 53002939) (leaf 121510062301381)) (.fork (leaf 467805692693) (leaf 66526963769417))) (.fork (.fork (leaf 62129722466349) (leaf 15935667331822084195)) (.fork (leaf 1010224360840251973481186525208) (leaf 138001260044443)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342113) (.fork (leaf 681) (leaf 62128917192783))) (.fork (.fork (leaf 124805778268291) (leaf 475322802985)) (.fork (leaf 4522493) (leaf 4235779)))) (.fork (.fork (.fork (leaf 55777923) (leaf 43085619283)) (.fork (leaf 53746059) (leaf 54428711542787))) (.fork (.fork (leaf 4424141) (leaf 138005152948451)) (.fork (leaf 40133315338245) (leaf 68725987057741))))) (.fork (.fork (.fork (leaf 99513654485043) (.fork (leaf 136903761928345) (leaf 4440451))) (.fork (.fork (leaf 4473289) (leaf 4391243)) (.fork (leaf 102814740209691) (leaf 56711925)))) (.fork (.fork (.fork (leaf 47245819920) (leaf 4358465)) (.fork (leaf 133606032564323) (leaf 132505178579089))) (.fork (.fork (leaf 137997098901611) (leaf 1158778375661147563935220793428)) (.fork (leaf 66528037642343) (leaf 100615582834823)))))) (.fork (.fork (.fork (.fork (leaf 42414448713) (.fork (leaf 110512261177481) (leaf 53401953))) (.fork (.fork (leaf 130305886822477) (leaf 66528306044981)) (.fork (leaf 4243789) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (leaf 757673105447744466510940487698) (leaf 80823165411331)) (.fork (leaf 16512158879041675419) (leaf 138004481728683))) (.fork (.fork (leaf 56498907) (leaf 4227345)) (.fork (leaf 140200551833775) (leaf 124802288148579))))) (.fork (.fork (.fork (leaf 133) (.fork (leaf 131405532487823) (leaf 54483429))) (.fork (.fork (leaf 114912858316945) (leaf 931005867666333557036501631032)) (.fork (leaf 62128917192721) (leaf 478410187567)))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 131403384971311)) (.fork (leaf 66526963769431) (leaf 747768376060085868192602603534))) (.fork (.fork (leaf 136904835899593) (leaf 55990941)) (.fork (leaf 106115288703145) (leaf 871577492225609515379708264480))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738221977645) (.fork (leaf 112711552966797) (leaf 57826173))) (.fork (.fork (leaf 134702322573365) (leaf 134702322065461)) (.fork (leaf 4587993) (leaf 91818415939715)))) (.fork (.fork (.fork (leaf 121506840682651) (leaf 466194883345)) (.fork (leaf 1193447346517305449837751713954) (leaf 4424081))) (.fork (.fork (leaf 95110776053773) (leaf 139105066262651)) (.fork (leaf 4522489) (leaf 4456873))))) (.fork (.fork (.fork (leaf 58384765) (.fork (leaf 1138976170883411369896294056012) (leaf 64328208916533))) (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051)) (.fork (leaf 97318524526737) (leaf 4276531)))) (.fork (.fork (.fork (leaf 89619526868995) (leaf 1129071441200555326253214793800)) (.fork (leaf 62129856700463) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 102814874558491) (leaf 463107498759)) (.fork (leaf 4342033) (leaf 1104319288916514748262167855166)))))) (.fork (.fork (.fork (.fork (leaf 792339658304644129070137147424) (.fork (leaf 4260217) (leaf 58384657))) (.fork (.fork (leaf 72020360470531) (leaf 65427317923927)) (.fork (leaf 138004481400955) (leaf 4243757)))) (.fork (.fork (.fork (leaf 4440549) (leaf 55417431)) (.fork (leaf 69825364353055) (leaf 41743278143))) (.fork (.fork (leaf 767577834835439091427274178582) (leaf 84122371432583)) (.fork (leaf 53188935) (leaf 130306960662733))))) (.fork (.fork (.fork (leaf 4334095) (.fork (leaf 57252663) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 120406925860891) (leaf 901291679798411096616602468428)) (.fork (leaf 16512123694669062235) (leaf 1010224359954776731096469012504)))) (.fork (.fork (.fork (leaf 56335047) (leaf 124801751228515)) (.fork (leaf 5014111) (leaf 54319569))) (.fork (.fork (leaf 125906229502117) (leaf 476665144109)) (.fork (leaf 96218744414351) (leaf 54628696190))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132506789404873) (.fork (leaf 55810695) (leaf 440556167885))) (.fork (.fork (leaf 29140078338053) (leaf 4538829)) (.fork (leaf 66528440148023) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 472235418401)) (.fork (leaf 4440499) (leaf 38521659407))) (.fork (.fork (leaf 4505987) (leaf 1134023806189564056888371396682)) (.fork (leaf 140203907735759) (leaf 4407707))))) (.fork (.fork (.fork (leaf 114909770817673) (.fork (leaf 54893079) (leaf 137997233119339))) (.fork (.fork (leaf 4211027) (leaf 4506027)) (.fork (leaf 4243797) (leaf 140204578791547)))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 128108474425541)) (.fork (leaf 116008879808643) (leaf 452637237995))) (.fork (.fork (leaf 134702322327605) (leaf 69825498701903)) (.fork (leaf 4972590) (leaf 4407687)))))) (.fork (.fork (.fork (.fork (leaf 53328528793617) (.fork (leaf 911196409186092210184164016176) (leaf 4538781))) (.fork (.fork (leaf 467671458581) (leaf 16404006515675783203)) (.fork (leaf 48933703852041) (leaf 460154348287)))) (.fork (.fork (.fork (leaf 138001528610971) (leaf 4292961)) (.fork (leaf 679) (leaf 96216999387271))) (.fork (.fork (leaf 54155709) (leaf 1143923699357457876775989264462)) (.fork (leaf 136905775440055) (leaf 4571565))))) (.fork (.fork (.fork (leaf 4465183) (.fork (leaf 945862961526514563876414799934) (leaf 118210990497927))) (.fork (.fork (leaf 53689057392) (leaf 455858856691)) (.fork (leaf 43433863553039) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (leaf 42951385169) (leaf 1138976170883411369896697168012)) (.fork (leaf 4555249) (leaf 68725987057749))) (.fork (.fork (leaf 16476112489837125755) (leaf 102814740275227)) (.fork (leaf 56695539) (leaf 4292929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54712833) (.fork (leaf 137997233135739) (leaf 4391293))) (.fork (.fork (leaf 135805324288227) (leaf 4440541)) (.fork (leaf 92919001391241) (leaf 53385567)))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 53332555735117)) (.fork (leaf 138004750229731) (leaf 4522393))) (.fork (.fork (leaf 124801482776643) (leaf 931005867666333557035696324664)) (.fork (leaf 127004935774343) (leaf 478275953455))))) (.fork (.fork (.fork (leaf 7147429601283) (.fork (leaf 132506789388489) (leaf 55974555))) (.fork (.fork (leaf 101717107974297) (leaf 43891023967)) (.fork (leaf 95118293082253) (leaf 1238016210762704572061983604852)))) (.fork (.fork (.fork (leaf 57809787) (leaf 861672761804897222335639683100)) (.fork (leaf 39058595863) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 708149458509379421723259224078) (leaf 4506059)) (.fork (leaf 140203773255855) (leaf 466060649233)))))) (.fork (.fork (.fork (.fork (leaf 133605898084451) (.fork (leaf 990405230067978467210733617168) (leaf 451026428647))) (.fork (.fork (leaf 4473337) (leaf 1049828770395719859609753681960)) (.fork (leaf 58384753) (leaf 4407723)))) (.fork (.fork (.fork (leaf 139105067032699) (leaf 4358523)) (.fork (leaf 124807791796355) (leaf 65427989127267))) (.fork (.fork (leaf 50064736314) (leaf 4588003)) (.fork (leaf 85222151577731) (leaf 55237185))))) (.fork (.fork (.fork (leaf 109411541508227) (.fork (leaf 911196409186092210183895384112) (leaf 4440477))) (.fork (.fork (leaf 57072417) (leaf 66526963769429)) (.fork (leaf 136904835670185) (leaf 56154801)))) (.fork (.fork (.fork (leaf 45099130993) (leaf 35738356146207)) (.fork (leaf 443375084243) (leaf 4489633))) (.fork (.fork (leaf 57990033) (leaf 4489645)) (.fork (leaf 1257824460501553204927940493436) (leaf 4522453)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53286355050) (.fork (leaf 55630449) (leaf 1138976170440675999679115264076))) (.fork (.fork (leaf 4489713) (leaf 97318390276241)) (.fork (leaf 119311307448473) (leaf 107212249784323)))) (.fork (.fork (.fork (leaf 4211019) (leaf 87421577420827)) (.fork (leaf 14844950634499) (leaf 127008827564131))) (.fork (.fork (leaf 46574649350) (leaf 447939044063)) (.fork (leaf 4440571) (leaf 4358445))))) (.fork (.fork (.fork (leaf 4292989) (.fork (leaf 42334217674757) (leaf 625))) (.fork (.fork (leaf 767577834835439091427274276902) (leaf 92919001325703)) (.fork (leaf 130306155323469) (leaf 67627817787491)))) (.fork (.fork (.fork (leaf 53332287299657) (leaf 461630923525)) (.fork (leaf 673482905652448238364382052364) (leaf 445120127705))) (.fork (.fork (leaf 53331750395921) (leaf 58219437)) (.fork (leaf 140204578889967) (leaf 649)))))) (.fork (.fork (.fork (.fork (leaf 85221748859011) (.fork (leaf 139104664461493) (leaf 861672762837914890463374573596))) (.fork (.fork (leaf 577) (leaf 4563499)) (.fork (leaf 34636696870927) (leaf 112706183602251)))) (.fork (.fork (.fork (leaf 4522395) (leaf 56875785)) (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888))) (.fork (.fork (leaf 55040553) (leaf 137996964618331)) (.fork (leaf 1247920940039705221737177874552) (leaf 1049843277800703140339202981928))))) (.fork (.fork (.fork (leaf 58384737) (.fork (leaf 138005018534011) (leaf 68727732084829))) (.fork (.fork (leaf 65427854876743) (leaf 117110136348821)) (.fork (leaf 4440501) (leaf 121510330736797)))) (.fork (.fork (.fork (leaf 112707257475149) (leaf 1064700371882249584611597336622)) (.fork (leaf 86322064891931) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 106115557138605) (leaf 4366867)) (.fork (leaf 443777786579) (leaf 53331750412305))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124806046703747) (.fork (leaf 58039191) (leaf 4268551))) (.fork (.fork (leaf 119311441272983) (leaf 643)) (.fork (leaf 53762445) (leaf 4440525)))) (.fork (.fork (.fork (leaf 57629541) (leaf 4465183)) (.fork (leaf 4506057) (leaf 140203907735783))) (.fork (.fork (leaf 120406926254107) (leaf 464584073995)) (.fork (leaf 47380054034) (leaf 4374849))))) (.fork (.fork (.fork (leaf 125909316690019) (.fork (leaf 54843921) (leaf 737863646672391243276268879882))) (.fork (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522)) (.fork (leaf 58384705) (leaf 1158785629363652716749034913876)))) (.fork (.fork (.fork (leaf 62129454243913) (leaf 118207768879239)) (.fork (leaf 633) (leaf 110512261243017))) (.fork (.fork (leaf 437468783299) (leaf 66528305913909)) (.fork (leaf 1228113899115955198962762645616) (leaf 57432909)))))) (.fork (.fork (.fork (.fork (leaf 99517815234611) (.fork (leaf 119311441666201) (leaf 89619258433539))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071)) (.fork (leaf 16408563441617887363) (leaf 132507057823917)))) (.fork (.fork (.fork (leaf 87421711769627) (leaf 56515293)) (.fork (leaf 4260113) (leaf 4407695))) (.fork (.fork (leaf 54499815) (leaf 931005867666333557036501762104)) (.fork (leaf 7129) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (.fork (leaf 53975463) (leaf 4473333))) (.fork (.fork (leaf 473711993635) (leaf 44535120011273)) (.fork (leaf 103916265447477) (leaf 4243805)))) (.fork (.fork (.fork (leaf 138003542139035) (leaf 56924943)) (.fork (leaf 49259331630) (leaf 4407779))) (.fork (.fork (leaf 4456849) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (leaf 4473257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [984185451792022408108281878,120139825651606370488344,105665760641232717844510,4376341768697282874661108975269075587139,64095750325580225478420028559436,3961659608259595000986059673678,14383355602767951,116292382422731106390103,8451416384296620163979120730,8448998237527640862274719836,8448998237509485726276882525,8451416384296690532723298399,559878120757257931113495510918467711,4376345500660649946568466981563312214149,147384471696,8212023098997335974059544729,8313575523995877288760840355,3822993396831870252159535780004,36775956645,38386765990,38923702439,40534511784,43219194025,49125494954,51273240747,51810177196,52884050093,53957922990,54494859439,55568732336,56105668785,56642605234,57179541683,58253414580,59327287477,59864223926,62548906167,64159715512,64696651961,66307461306,66844397755,170744811708,7933077041195102842633949373,1901354979518,1907260625087,127989809984170758337,15624128417435852,1038482444534174224814288,8451416384314775299976958188,303476245283290184458277105,7824191961460051536177631475,14334971185565947,2414432684983263628590879497600139828944789905182983,1761687081224,6992121105294975251100876247306,146312696076,170726461709,305741993610885359085577106872766697742,150605435151,145238757650,146312433939,86238722273439383881367815941645631050595296612636,147384996125,7824196683826534405822845215,281811264703101614960239757234191733025,1742373334908354721985746282562897027502371,133426352421,114098213158,4375833734901530607620329944518863458611,118260847290719539509,103009051139467647226166,121467608145554379068,117432083801528930634,281815159004974887521045105129060307276,252573684006177816238196290913606439245,300707184746433506198922790395136668961347834205,8153984033592630577723019616,106551312390378294972769,281815158975264327168581929053797486946,265865153430275555696232120871325012326,148461097319,146850484584,91719977986751634469926901208583196203020626432367,150606221681,1840079802738,959924146214113622600290676,535943926570914310802371699988861301,539513630661157004796986416215200119,543083334751399698791601132441538937,544868186796521045788908490554708346,328339924373105307060460657119346495867,15324652449206658,1797660381573,1803565961606,15320253865824647,37808897559263344393583656522289547,20182292932555094292246288791279929949570115919937638798,1031704150026294503215505,145237709205,1798198038935,547203061275896807994572297112228266,311057201673539447808240220712296157612,148997968309,567164715057864448183450861143331256,1846523040185,1852427899323,121503641340619854268,1834710438333,306806014093868873628156406454549713856738529728,15478992077164995,1028742545615871454319046,1022249291701925692150216,206045106198749210526452109920659247562,15223485031092683,3070233959825051595825392325068,14682453367886286,1786386158031,14682447462109649,281811021314183953288591506789509632466,337644682622688423273093138116352283093,121467801659600867798,15474204284391895,15421421283807704,148459786718,744514928639442165427915797643880244210234799951090451176727767535983890916,123125328636371276261,69235813989854400959545846600167,126764729727234609640,38682501290526603175637321275183071092642286,4721985020816235739213540194724495856114,3268289863133344097525284803059,730416145139295392617681729139864373028979547398476276,70581075010332554258768285503992,1051739546661867618931196,69235817621503781829328489484799]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 81611079910666308203708177824164001948194809585359422168800573112469635605862333936099960995200289626002737243226927275526887535435620073629767373711967814539891967035924558257910942509621746119998486787494638667667170006013886959399592216230664689531241515669338740435244270537757801337357589722122399617925860160160800383774333983603492747097292554984052795570852327804760011478140469479151513958752844319766055777139928273441560659807822235336167277552758588746212073261067997325423874246350706580157422974214803517079696578509119158315110598483096059929718733215074342297703688905693643631474557925391704037499855275728473720793429370049260292039355016124359355268066950300798796439664632186207102577405918315680721161283069133412472873407528274834899217323741179398131855645326577236165752197691288219175809199533205912568657987271496817326842757378155939937761909674889547203428954997295055463749182760367610092901402180073709014777356017532964214145544877961324205917089425039357312661153547486232065551934229731223296890119011889640051836340257493086567195186450657307084136555283702975453743122743024538537247905987335947960156150509743577448248430737710390088501968912071142698739349128399873932805295927706183193829328825338101927763299197955229258247668165348108654479596677695138360592441374135880978252522045173901175929138675808601565684511952806183799779881764994596212650311155950965800799132953076330896167064314825437928380746141045002515058649163960215083163700644951022855969878441238258652645282074777627118071231202132579015348595637397081307768525110058523393630825101795443556362204930870405094728443137198617844227303151355574479790890110899829300407474788417590692975152086927814509038335298811923740033047912694019718860787581282623226535721762889170135174379003444470432268035113180035382874921873462583095876892867003401434350855008344319702964381683382887494970436235788485379856735296514373960798542763155312543072460944983589936805964100915598100396663135386828454850125161839496863336220987145303891788947876896973537684476855654497967681357223285692649318406774068223601371796973883860414164720494708465718024799340980853174731471953953643354139162547268915020540648483807567793088930118341265950810534736609964792068542167576571977191394561138818778354347988110545869824202744890728085474283314177348709028548606161368732342501163590931892728988900250836428568659880717732674366892702375301547423362676685798411355220384988012080824490074665577025695167049777938758880623423059081414891303106065652776200727066230773776976415505442582002772240858688684534167165136326908703662506872565398464602639422303797514811629378559385447278119078166271457666746336534351160371611191221363324843052163454656744010517685712635496722915995811494486064814025769236715151464974991877689725181693443861673554206810703172466653026633774350792943647805818779793091961622355517870431598801580009673482178757099627988615115916574978312506478152436325382278942034808278775047880953230839440675564017028456635499966828375841043099911742552946186906408169370062722087585751099772697554208944413204936869059067580445501419584067283942476113111996282173739458070953863345191406495992581740348762270423663602433357376706757301589202941781725910716652421877996665948340779285757828596520773911303231942524437798019091271210)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [567179788214572678761046820105851396,147386044933,3693336544184603143,4615343940339763719919879950860,148995609104,122688934417,15025548778312214,148458738205,14928779943711264,122296565148254540321,127161046494980149819,1051739115552189626389052,8398524109233535368553402942,4406449951068604389518596624546099466816,126372767029025149505,4435693453753703026362570554606297911874,4479558951170266225448576537063611011652,27585295333006009325259093646643781,305740289611161949215212099532488086087,128386126751916298836,8451413137669663191098036823,124300726873,1041729071504341245629024,121503834854666343010,126764681347112178275,123918058929422537317,8451413137669733559842214502,127161042247548441196,3367337155829698736964179202669,90989004122520579011160741663113041916900956967536,3367337155239348876812875338353,4736606528769869814110629977566932472441,88066000728069408861265608118170708138271052141178,303082807363423605350829432214898610812,69235813985132034476676201386622,20402606722,1870148244099,41945271053836209382297112546185861,15122317612913286,3268289863133308068728265839243,70581075010332608579074835452559,225985960004830868458990729612585734801,20589403074207529472151292857833917951619998830137348754,15623750214062741,271179793743935201531046476141237637789,145237971615,120674974606304744097,69235813991036703948119510979238,303082726124846467286565897874597745319,4736615763168766612058005986942802563754,303082563865569638664074849975632401068,46935259005056291691348917409258768979621345560441043971487004086464418495,14730843690865344,135576195779,86176731845,69235818830280045900932190638794,549169008486529847832570688017601237,14590089022247638,43893531317140859200334999466349272,303082401606292808860307489078749958874,281815078043705989663732045959830704860,15623756119839453,4736713942984869075854294350433337348830,76006292801014731719675900597689718104484476097249,76006292801014731719675900597247140372899712733923,334986226591506927531424716490396046053,46710264550,281811021314183953288591506791925551847,1619379994803405900124469809627750985970999431715197690,148457951995,300614889263531903454988079865652624839596413701,14827588903342854,4377674729290289191532623603213304697617,36696158793412051756081438883673414190600979,38050785728366271037101402263578884196897566,300704310045651759818437364101932021663586685729,244597423605445758851427121000583959330,1798197318437,1785849221926,142011306808,1051739561584473791107897,14179337922351950,1845984662394,1845986104187,1857798706044,2579132422782734257734509534039403179890805988987783,42269611266746657269405941041075081,117432079554097222538,1031663868564554741027723,271180036934751020713509114522490377101,1031694024579704590013328,36707436011432756142875011244777478044095377,2308641085631612934034811810755975228691349,36843219267795362675362925625846748806222757,99063206822,4391787066999378865508989894490392204203,91502756718602864931140991584341632781963547695409047832997634246808502,30506011840789485154589468643824569,1742373334908651827594289330113335296168891,64987088914085874998857036829628,3070233959825051595828614075325,8451637450077511537241461697,14836409692427202,744510897803251028614988903524469577813473853063636691294114344724626248645,67237149145334869059041965596307346540899144569802,233962301564917945434110957298710516706,2504638410930206115896554092240310257161188,15102668250126917311322110278758900386657296801448050307482359712643217953068936066369038784766154262025215]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 52259136298762611674836293889191124036420903903996291670584677503288198056829688366350932576850274605990407490782691979350828507072941052628342149082116483619049563376190824798724039588606120150616292151299205261871216313300965014664710770387664056359781149655818131406924102771594138122781345989029681897607036291157208474234636280176609468255117298727737985690974110604051438709450816946620097682016194062127414707139583104010697375546445797689377815564913259560209973563682934778115171951434209951462645532460676189745412659561616872023636629063906510451493880075627654011417894681891838588639543078017970151888831620798159202087640300899362919805376233546131639344979711806136420728393618130347685399391182928143179024939358010180232348466256865570994066256376011315936232438744452619467431737186368734522145588666952050601285551955090497401541595883334517717607022145205786017767660542716291320270883835855807355507155496777452856265164924276482174552903241458227755826310551083709710727317876079097679911004261072258222974608414354089335929720869949576812230377189973372138511163717669451076790635496356286760442030925414020128529976472100835570541037169456637935179330869684242325276046063989842529994231103591055507977331354552140712870069010517608568321962687698750053521227535369020021968091630196208818327639839902626940457987229082686930409120839835523421941357712587785386644889969943975550753516503067157364922145591686899821903828263314061733180335793578659139068068748331014242690247451150680324689226693064561667009889252205414712704714174254804993628527920165726886644273009749499630958746610462940421837444887644366354956642313676976540080282937668162600345053562795866988833068983723320569401091553320055610024747077375897625470865501188799901897709092406147162532559786627436343983892172416749756990429112539709184501416588780771359490011350028452980747428952895981248869848972774042362351445845880967278765401172344489804866457114885431138444456179591013810378013967424168381554130204962156621058604823738354612441966097477421420367925074828244160317714609714144653762389797738335793175371518110956936314174881508519462011742888525278105601541370153152991980407726789653563640868918646677912240806775480479916459679976104895642554013599795460226787266732816758623578502711860794246947258039037319702994095642455822899644136562170565122033813800312396014089208150117937997079481779291669286859954414358393769074804078832773745924569487044432367685533117879201899868548947381429328958456302972121214613673879897516634318986709576961258731514796344788739068595198558778552183618292520852293274672578918006332154758274869098342617383925051482815265491977513319744375579116347959184881381292422815333708616625472671189178241218237629909094808178017825307499168728478616553037712321495391627381026721287510468182186901292706460870246300676415160469588341786123040504380620537176899969597378964803545029777755534635012786798760497656310824232533407914801640012452206629234598974631269344035764505504419635429291135024244059865804380670618173122484045472679647054287161167333709572040015410181697153863957582389907779695819869184071677858040155428591459482605757504645722975928599053584305981863774107622217221913114252913398509083083961523074610955591770097478546358272792)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [8478225339785099276975205795974033574366893888540268643451297091671740310609969588339711745823746,4391785119888056914948629195554268746759,7879807271528807347859330060,11614021588820794455388740058543380800492321269014600631786605220890,4391781874544064005652832688806975083596,36957490332997275141724112059820146973316176,128386078372599272533,4391781874623292168167097026400519033949,36957490333646312249040965513386459014468706,4510083166089605104242175311648628249727,283144549279841255679351079270186554512,9833197860365142662722582444608522269206364668666198791321,124314375698778887324,305741993333568655955527711118776997021,2308597880853466532602515460541891543831711,36957532869591214473665751888778700026647726,4338039321449963725856814863535,3961699507091521129016755229874,4337971620718603565688125330611,274454940333379726998607034,123918058931033347261,4912455596463784758257938601150,303467979844908465599124675,69235813991036703948121926898884,8451637449356935600889205957,34400759434139228051697736707478726,3644650234838908657026756777159,3723878398533908730527935632584,40891873363221060489675868710016202,25151445804319881619076569864279243,36997363477330665144080504037938380,36997413008230420575052420924675277,212686865177129277677183714539995567310,25962752021862809743218582783792335,3961659608259324778411347678416,2614616411533125878225601500369,4912437462133768681051288769746,4516285764802221305012859180243,3307908780684086572792720856278,2693854246634682870958395888857,3644650234838908665829292250330,3248480404358026903089244673243,3644650234838872628229737813212,3644650234838908665822849799389,332327446071478709594743429250420479198,3723878398533908756916214699231,4674761435005335321266385851616,4120135278462438794664872514785,4991683760158784831759117456610,3723878398533908756920509666532,4516285765982939033117443495141,4516266421989107470946063881446,4516285765982812925730270483687,4635142517454610866996138087656,4635142517454610866992379991273,4635142517454556817199781778667,3723878398533872701730916668652,4338039321449963725853593113837,3961620920271913868842934473966,3961659608259595000986596676847,3961659605898141536976525071600,4575694797429831507103957062897,4575714140242945341170752361714,4575714142308998702820923479283,4912455596463820795857493038324,4912455596463820787054957565173,4912455596463820795857494086902,4912455596463820795851050587383,3367337155829644687171580990712,27585315112239720600590357585597689,29856974738307892383682901658998010,11107018054345552226680508951688139331301643517,10527187777519456040206032219439163946605876478,36997383284371293782235699459921151,1762224018690,1774036620547,1810011362564,1810548299013,1834173502726,1869611308295,1881960846600,1894310384905,44947780779418154409083135273932042,44785719597174923942692205560665355,44461379309302662587322272380753164,44785977091124784314196519618745613,45434994447018386152554990564087054,45435113311025921607346067968169231,44461557650050641426996599906440464,352257994907962838021518780606034941201,578212002633638396551788109022762258,43486734183713736334517103643923731,38803245693227757678421519636638503999542548,2853094192764450890442919110687055995639061,2918428407213271075427887035313955492238614,356253467677403672176368504069425141015,146312369432,146312959257,5397653126802873961831221794075,44217990394058842542234905365320989,44218069622222537542325996582737183,44218049870799285927118155486926113,44218168734806821381909232891008291,4331965884616514659564781777939880580390,7883151592712914041070687529,139865724202,139865789739,139866051884,139866314029,2836760639152245844196677129530331121489199,42269789607494636109080268566762801,138791064882,138791327027,138792244532,138790278453,138791982390,138792113463,343618012935360884847644034714212701497,343625801717446971383782336996761867579,145236923708,145238234429,145239807294,43893095480028267547037878207059264,43893293574614250444038526504080706,43893650181148394655126076870432068,45515688248320401180953658309940550,45516064608692549449367529447626056,142549751113,142551323978,2891205817859595998350817066719414035322188,43080907650892724086363831092516174,43081085991640702926038158618203472,144158790993,144160363858,43567685481380364176538565123380564,5437267208060006130627993769302,44542132587345121000604190248211800,44542568424457712653901311507502426,148459918683,148459853148,5476881289317138299424765744478,44867027501375695995801217406473568,44867086978116139380684467528078690,45029286778204909359192795416761700,140940973413,42594209048568778996280188279068007,142014453096,142011045225,42918648374063510722972253082228075,125503519517135869293,125539552712201344367,126296249811261003121,126332283006326478194,69235813992955435547764557419893,304718471399322379978114015802753807876628780407,124314472455802131832,127989809983096886649,8615846824533484254498002298,123125280256248845692,306680969643900299284082773380407430334061319550,306681002311007523753596387750067996978967582080,308643500555585443059565145327721619436400121218,124710789224084608387,125539504332078912901,20718701016606833946124345307835436659950225722768987529,125503519518209742218,125539552713275217291,4601143073207005451210001295472451392910,8424816474508384708024341905,127125013299914675603,127989761602974455188,8533633080181671171888518550,118296880485785015704,121467801658526995866,119053577583770801564,119089610778836276638,120710959421247788447,36456603330169700518332240666495774925886882,36456607317853687880333414295604730815157668,120674974607915554214,120711007802981029288,2447292253284708053270517670192616173474352549959083,543652193074331871110774166021543341,2463369306589456000296122675194262613427158792639919,3049092192575986951805936803254530428999089,2967424424514961720574726897470906058249652,2989202495997901782236382872346539223782839,2880264941901751981802673360409854716843450,2308641085631612934034369088898206199453115,27422946905149826026989548906583486,304413576891686011279253352534727824833,3961699507091521096030601090499,281815159004980933183323050765439997380,281815159004980933183323050757386933701,2308629782568803804637782431802339120911814,281815159004980932740529128797250000327,281811264752620426047860531181550573000,40080557174451331428278888808519113,36186334530543126292342419812619723,25962128096456232452716146101065165,25962752021863695240988312292726223,25962752021863695186934120842270161,25962752021862809743218582783792595,25962752021863695240988311486993877,22554891247293665041364514097960407,38620203875945421084130078857467353,28234342353513698030934110197618139,28234342353514140914921465812194781,28234332417352386618296923287557599,26773998937976215624573411356120544,26773998937976510772478590708946401,212686864880023669134136164101726901730,32940752769725387986456499514873316,281815078043705991434781679190300431846,779403795321929420965303165264967524356052854979074974616083028019633034728,3005520094411442905564027346306787143685610,2983742022928502843902371371431153978152428,3016409130152912936394855333744603726452206,2983762629694529639861422054052716298442224,366887292624202845604939561667837629938,3005541367739193020033206469144709516924404,3049097510705073143356518418895975847990774,3005544026357473576047363135114132470994424,3049100169323353699370675084865398802060794,2967408469316297797656129390274429104002557,362234264472209908589640974855810127359]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 236704538448819494374174945068512400673762347459361986248855184469785590836868318634422948474565308397098519064214742404721064892182860146151922040012609782006996563620745070796367220251978250970734630290687671889605893018441110720401338177877333696798962769376774834921932565863519106801345577610383107191934536660604006091226107804875703066122685321604990212210984390335407155262191229442071273469234371410344297041890295700477898012492772600833123153549724005793727767010795892833284545441811630149723098548171752524963568619030469347066103918705067255149021254634332641415527145681261517139830714266283806783642865765375323271993293144970578123974752436215395935943868195099267360540913939035850369188373644971697050862428720421852411502779537534198272139953593487563080337247933163798050213778813620436483198787091881317709979814131090096098235465842977968760397041706629928045343469544306153208264761238954648695429305824240233601670150990426665517167247842473365543135742878192929573633570524146880088739259775635838435932326899205320021962724198434075288642615146710168234097458464578911170329682393546156366539191099329468956068361376191293492378958715271686540068248729496336983892118881605785577877458643396478337069927487341521260351457569183705315424349746963976911715813555047281091156154261742223578813877074774489042452222890220657141426188479562041825625193737261019195177917201293382921538657972572153965189445509331976725693635123754132675150643568424297642087115756684816153760728305139401701838122126072111563368608076617644098479757434371919069821116346738081715039785745255036627968327324763404662119836185129100974676461802971647676184744806264999215303320696312558686325901115519770927349458325420394362715021434648870857194127813839763508796817622280019014911770098810428215503995378035182024574694020381323571451090576855710608303343029261030957046107673731303136210131074743729857471190526107566611147155466603842039316688542439013545424172077832376098381798054328476997271185621913766278721311702098990135564781493262708012817163006830100050811523512518816329687500230915217074017729410994081253007979736079279704100770391861859937108154676934914968572828099884053542926548222904735070638146664688334375597606141026958839473761426007844060395716059857301731830038144229344739180328030957375508326164187613301116657309869446820701521863958319740930005677367950265967981414608287483664669224412275563337612828433338056724681653783913500951772995871243718688816104922584793533138103923616648380792478862289171185037900555520259843818017020980704177014687601851953939877014411102551979264461455817904298389640944071901171191490450943298349593073637806309564778611084041758306384574568818450849533519009162561359991768843581424205649289825638702253556421425490532308483217840586254793566488831747055248090567371954263266991069483399875451855353131616677128828756680893031026762395025740773198453266227535282440416737944921046587418090478547635454943457851600761554732020848191110828247945345298489669978943678217253789200702883297593184208779872011883531593293579978343754422556342303631012927293091480296270452067041512873642751331141714954266981316370783366479206235061331327809015241641032747194044865977248119213145930988297865941894289266864733516319642530271968861557384575361626590629246515346190570226649662284587453170483101545700761376605824227271324723974581149879638928581879986182305721172917723484892153535303471180323036351287327674843532255717730025603373673884725436954665249504099198586118559041576804930395211026919259855110638939887913923047889812148478014741116959576773625627696325863146102884289923451179691215210366245928472352951729522082271035172859361303341660104560220378933136912279598009757143931430430068185473998628584841099223492480133)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [362234994638955640049776236956856423936,2967432401262328468139465179081774431311363,343619473387689757902320179812118107654,356911753345538916631358250414921553417,2989207814126987973786964487987984642774540,3010985219048204716938492022647257755358735,348937034487164901942389065456498054674,1366734175297402195261932015607700364072468,4516284557057119418480484128278,212681753306747125441132805437084669465,10750244229500660261384961928487635270782686748,9278111914186125189591546844328878103845934621,699389860109333570172621569175403847986777805692569076581723280927,281811994919366157507995793282596869668,113900803464655858482271010776978790750782097454304584068858685898543777160596036336326194,199138920914074981077034114235669564068797784888883,5027127198376538743491293420071306101114084260039956993593,659893331653958006471979160826178525357322985371863069931754395195,2447661063330048512720323292452462393105861654451773,19721992341941682805469672339437155862404489917459699267,528804409451703547040136027015583305,2381541227160701566647584386968103480880569019110988,271180036964486970131713954655714940493,1051738321682768973370965,69451851455214804730135746549336,3060266629551502294751243911869953183558701873013884552803284504647261,4269898485917488734,1200322533848503397653905543565075848527577961305216614,314843668570594936916518883328865733766395893356,568949567110239497726448377653204589,37676208563914238616042462607771064349070958,8478009210553279853588747889,565379863012743101186143503030163058,567164715056655078543100153860986484,7879802549162324478214116981,121467608145554380406,8151546701669182551683339896,4601143073207005451210001302069521159804,8615847119681389467405227647,291121621600943313329662244648699139714,32453915548341664379848678221158019,2463651767751917338978543133861146590904469015336586,37676166691284854024909020172419562482013838,36711272118320581805234073728503995969934996,64551319513147369593760334845589,7965365632176601307259180695,294727530659368134573613321104687364525334304409,294727666776302586936353454073241758413459920538,2308641084900990620323822835560223750755995,2308641084900990619114897015945594576049820,1051739150345117590460062,8534839054684247048303482530,536331471165347983835383557687187108,37646328109550529529161507807997518975620301748125382369716729260180397779530321240322020633445718127647073134166197300821244415940482,346273872907291947653019630327359215492,233962301564954213651421278132505647001,20586999988186794760445453190219685738371541200657291162,1017796322570415821774348220733730021187127873902843810,33102714905885143372003351259256739,20581008925592790098432349174292162950700311183783729062,8533626586927744031986620327,2463369306513232750105832442453505226757634267387816,1087678948647543052588070714242846047759673489601791343407100916307484679546352116407077124361583037683417528831769787009760953583914468484203919328484931544797920698190877557306200852710205386516341037034,174020327475717699193914943912591492882557550764507566972792168582944213820609670040362537162922507222346996287030331672466607705172645489040194377721,232583703053369215450647749713217645007252017073218277605326003301600675148506339846229292371515391]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 52392028793421698923644713874697865428923739499100243381368234352333947235555019011346012357160009087083995268232739774617049614088639632621722291840982669012524724591753205609164030557282045245273674386052153864055748413179853743553970993999189763476350459218862494348901991423916553999796913492257396831369866093635172256014398950797285707486001300900569996066697884567936718819240070979274197980624576068036453050377301359910263051052743713814234263160169579017944301300698507412390171488500534288787883172096103258033084024218005784186624173077573033637466355263583920316030745063259420807656666389241351421335849745418557459139870935407536369270892130821110076192758650541707364415911355725334868723956030571246008618743175907367289155288654377225731437772566211305343012012125485510807336428635830903859257659587227545508145564797938413027477302571414936486602876485534536942116492958713621463625715491191820570562334970540809374352660067524516368109852307897694993365029496350569575838969803452542853189242626896627874626148318786657731599439707340921901554831543354834317021626291538442277906084121510662059439358348917307654744136921726240444147467416325525101510788004640899303026996671501628104080227530827212952384985201402091943724969660253772427199045820776869983571033465572365139855304587368760607606206813559670786461000728878261091764963782824647833782770820067806819622523621348432211356944629682993384555129251799027550233115481721138535142756240663636809931840955675800679030619121716902119688517992823532466385476312495758559736316664653408983331688905071773801390963980799055307458440619099327685103397776514219868864923319718511110832623973584599568903609586044466231187035976938251497992584821054613665333336921910924049140347528703641816001476759273863765048330958096199133991301354195558836781698452772317643507098222938033840538100724830826140304989490018497830552819072961024010181132251106025335332451582278679763171368354023570590101203603275532920069420109305883736388023118900677565654730664170250555609458600137100198141340086508594622753890922656525481906762873242980839855503461315357585164142814513642141550248548196719617045029438587615797580483651503637007593671546426094635697940221918367561210998320535497696900155337806187848684616511270388125516755228176312635972858749792106651839720830433676267637649262163669586291955582834747874069290621053729495218108080255113995196036304148850494249922669439427917190142611651255744546043429178162134056822894642198656074949681339802280386051096528992792690299865912966102820317729236919006719116090018982223734956529345487141758237828709729530292742952840258268286079561710548440488306872591741042065420486609520232823881285463176312358324516097344531788785280783837302229492698234028063118149547682835340770637187481428260177211349641149031165013971168310081028642303081679344886310507699943395136893458258694381698262745854228568848800940375925897229184624425683972305392728636945537264597853596977015280545986793739912024)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [308362748559220622217939100436719052870061207157828752592272175800664978354924587529069095804264646405832993049295370199158724872577849517,20581015502350256088817641098981875265951014718755936430,300739710484288531277291737538220368965737846963,70580908382810644895949970020534,2529137504543194253900765099581183598892506882873533,40242836246231324307301269732038846,40242687687381390667784776989448384,1393962083591657975272665940582864705296578,294729615913700310101699999030344873209300621509,212686864563100137711684613937781184710,44217574414771062262949809348253896,2308629782568823617723482925987616550820041,8424816769656296485252339914,8478009210553350222332926157,388383271351148947654082749590533698475403208911329331158136494296,658560318515705160008296009703722559315198462221195482,112692685562221422453917425194896618833640752834509375247128799,4599141441807194467726730384687411337440,1404067682865635232410713504597366716720362813429361222193617123,22068053988433535958433386604140772,8369199393371902084001929445,2529138307680374873697477509778759247929756597983462,4601143073197098299838614790882188073191,529029348126754341461529853155186920,528967173823801500350312576574396650,124710547331526498540,21331672708349119126098409989711978563606769079442839797,772005123213480737055598422499585120076441081895478611146929016472655501566,5709426375457708534737918261311408079726876931,303747420935432045086235867252012620039,1916619180667096994185319697409893800614152,508483306337283484641688057253081839302019891726226696121080237159153296767348074372026223929047000389916,1022704966094704507959765056701414546211568955770027225214116083599451776754970082145063770402,1041729107541934894618931,21332300052440252241552830420122078134414242550391871799,212686864563096509901100008930368526648,69909257002875335211928843458875,35992595757355259388912373816960181220776252,35988392737945799721885320467704800186833214,8507248038050211569595914562,8507248038050141200851736900,1051739150345126180395334,96069906937343759974831766381467940343147117207918697803508998408870229,29856974723800044138110248872810838,37484279947431151083997409745246554,567244099596145945448374876422084956,124710595710038120798,567245862637950685594807562069449068,4605853704214400878799170410252140219086325480407351189512073864896027100384812079610752879953055709898316153,1404269138608434763551955130129991499548420784681213782790216069,2504629105766209310339425597183171434551687,169926009045180370942385815343319610645312061496607567332936675920622343751331160023097142173078685163932044182005062932940036572,19721992341941900602135886924655322919983420502490323421,169926009045180370942385815343319677403059553839513274602218174912996759117614261348517124150130455581508038461548710775618640350,38767637589206278546996329508503939661058908493500779726003495735493506492086138128637963675716243056034955441896589019028219867798015]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 38284248839042476749358339103603969605571998623640220981517840849029729791531578527075300355117402094880287845153397769744319566228175166802637838277533993682498106702106324909926623889595287655931507939219876733550926854028099703340086074869591554876917262640018396380742973086007966137734496164540152245165227191684981845120644024071538198716489038011438201305729924797517252429982977790223228734551033886236201112434535505541981615948316886082800212968568459402822780028794206425825160969420417094127809079735636545046579543873801106513243391362131934866299482039468371092063203088135058089046284381666191660812407429680504633804466752715183370434956959550297191730658159470620328597896015042472269487400562256051659540229667588291632804956400926204696452302025159057807683945041248989797818817543359911744260393512582112767582011020226052922439344423923888956812443677242883890471648653631284411064378380534603180136781292384061017714141279644432260404489195114166045500299847392070087325438937133728666898060684048609673672873103526361473082940227416923764076607751592819676575028635731797061325773072315072821909077736513235825064128474172213208885606745472178211673682077809618109099856356020489542547755781732934699702172685091767143749704836924127864107101506734777497744889831432014085039921427640610763210690672656247334894689407882326024765625000686188315273589437737716853468792233879400710175368562513061680724154744954107852511743161814801175489748080027258107223981519997116812829280038137902151079943288192657834246934803875989287983398105358227605031083440859201936653918318241525620682793504565839311672646987695878028280173028667001761330150381415835315559109175671942481805348314709110734900139910314014208302282614832702305127226539855770834979760776748116110761884672194521557696883903499638883738459832284891041800280570875576205876207243062124764454202457326050890292685217061488143783609091151919175779161151523220439259632329598325389773483901518861645493028755596415234799999092729260560977808970452868327803977435779000994498578884659728601692497117346701991585127651316598421879028566949951192327146508596248497446416940421561517046317947934209489803759160899675369516256558704281866189376406081858469615217703118325901899963906001149049540750368073441607573716392138362048406628957338005333526305456700977530422665732255964981455339998733089070919237635640703016594062119268745758518007595852904267600342650471594581919543537255109090416002368327218628865517940824191318866756520863125070980759377379084792334317976872457933110662559699824652631703175384944497784846091586662996869910171882013767218868375854916935614304201090135232712859921905262898638413194676743690920108172401863908288849503269678310414797927642622344161147921948131079509353248249808336514815887498954193170746175018147436071883947180247826029490710851776124428609365194183944296668918111935861687153044302393990965392897200678990221308084877)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [11391492407305896442882764830329341367921089474029659288993743870589,5709426375457708534737918261311408079727106694,329669314529093158654852810641228864233,7871567611459873001557228242113806001822019005800850103119,2529138307647707766473007996164389587363111691721552,308768000409546273543840592496211931698878585717,30506011845625926320801134388353910,2582558971696748610111336253060657647020163655158340513384581681340185814430332723825819893824630459665968356967881743223,22068054025910384210657657361931134,2967432401262328474184094277154920304843647,2967432401262328474184832146917868686908288,28559851377683448706738260313906049,11419293821338537216039977538843305991567022985,364890610667323539171432352405479234442,8315993670584956700441746316,43893660031469478900555529853541262,233962301564954213651349202958898174863,169752217435575359644756891155406678280929964568367210699669,233962301564917945138746883735559314326,38803245693227757678420338756772017273740183,38313239084861586413867078670159809478663066,2579199332930313723220122694650133339585197314055067,1430235392552879833874219199399971367435937242513702439151554849247369291183634697271379022761310243112737326253887266693146605932541031763463760018250751]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 845680959193991520451051551817828047816443687618138375842330914496628922245750011556790899910285219825781197890916171256668177790587131147563116911735333102114788084574482777246389339779502327113932902356230895845746175061493583491475850256191640017351475521151691498542579544687624329113082480887778230094607174965831942682541958634026289861372038062729685014933261025801876661069787149151053074497249258709763373007244369719668425015604243001068434534987579380957678482083758449553048453989159474815507935408648093826739306222248500317576601495046906115848867767799085461978008054911045748564399035848149469149218930319959223507470417085913743433650339552348094296849622069503000760885646717564294583941901994366789796008692698201826910967265369757114254667321568069801659091099023307510215584308883784952694637967512202594489353424489414317315516332752700014704503952062996272244826036056633294738727021245265240075672576295798069153594086579261139903422490259577836945569067292771769033397136958852353826257895998103534049204768923001602248524415931187266717862461605465706676179173734091948133363866860664604092942267705639010424749501682285252565800415621005817809055188014433189583629655629752917146112403858037370753463323314297747304020256788543609347421440493934471202251376657263503148934862969858809536356885719724713204643409187982530361581944854569437901295210662374987244616501033948724559339660074000994273193754313210000281700515380700424286483593638423263748266586571906194660281497689153133134933638713354961597183231796935096138467365033433824270233063172043103090947994724607785242974650591344682884622940829340278985849741751320809852722052513514851353026149824099909956948357390635966744491091406189223222394534537387446809927198128759712849116559158709490691320567266167261786011034890722393218550843911369433478526408365416063775130946024722970140527621620452698996206462428827111762300598568141465182485500934589413031918287915492255908074788410300667832313580176362686986273337418860022296861989273699688272815503498000978608503341846369876862955552086387449184746874420646323533877996678342957287943193888308468769343807858005821105288475098953479115076582470044662894832473623742076690498732268739469569713944313613179832243049756344563185284275703841318377833549606915460619660562443907230164725841068930874146242420362488384126686899559847193329211959013765591923379408971239353671422213266238065196048905881950418608611790484432839557130915540195394544707460630617760851469824846876811696837228744053578991949262486983215124124079253687392194914608018816259907397906624332408414516574274572973232438179028718294838472461853488178404479426291656270894194608987739182102458135100221331323844532010415285606835501844283040564967037004373527010534855694035801034534972946622786582898017937944789438623062516760130991409533191870711396530356453866044566164539720190942700131270)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [613662988083073577086339528817298108046023111469800458,27098418445551757512288463173426258,2918428407213271075427886747050593991695508,315253780724700758070231476203693196162007489343054671892342889227884148719780028594504359245311328413050758498458782,134470283181817740531354526329401211419010888309922,233962301564946960096539601573296217251,29856974740725743986883362989513892,6969751784849559591374207327059722608523394652138310448315868593560747,5199502925362045989410672745644,24665990914442893041162545829457291687306370221,111085747517962432178375463102555456231118549840726582411828398,24309189865680230929183419113632514297436150959,64551319513147369593760334847152,7880733741073656191928868017,985574056089770304439594279225908591336628,536106195751264281188677644730866872,362234994718233369408034506071582579899,2463369306513232750105832442453505226757634267389116,281811021314183953288591506789241199805,34400759436557670040780546606636224,8151539913789796376506342594,36707063115356602951859854686460380541197507,36707063115356602951859854686460380541197508,359572968685790736892893469039371951302,40242836246226749388602029670440135,366887292782708737477606301156369898697,2967429076082324603288062675563905038326986,302790669853554606822481183407379180788742462748,5787361725185962923444386732569228795352118230907041455392,757343214718162339792506092133307110483648857649290531,317867902244478330172398832519661052210325757226,38389434729838965624041238359209039605731581603504089446282350252800645923248895675576228770669288512917995476356487866041238376521186,568949567130793450269223302164749795,578199039156478248738738522048011748,50021930196620957218560008891759213867010840393587260508085735,578199039156478248756772711766793712,9144400001793235046122191244657970749312867828,111292573170043260181989153629110097723158288897654837595020792,8615833542823565050775150074,29856974723800339790458177231265275,302790409756201349773060059964313515115591867901,8207177064947582464423992831]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1261769811923531277630836041103783729316874467491937806798920459950588481961969467132447347189062730870075342598309716208970996087162576994920359384691063523779586856445720396777934483281153881462054704898962010370379678299933777277809888848535717883947297057984176695194889990801416699476337070786803572059209000862243772182245047878655336190357089592960840297210717959116550049627720561108906195874345429787225085937856014359066292101960408551739932971191390503348044186127553048591092334853783821470880228546935869684285986556824587481567915241634918970122433968852820345988312928995120073218464051298741949706680308342835891699091533841591713410998651345154152247245737401387893443028306300818507755267746713296758057691898600598275566831259998584284865334216228041286440091367733295385057571007578609120971953293916697154157832530198865011741459314785859778442248759639896393890878883154842621885454940218264583408614983645786740430890913392970522853943286982922720755190181960898039943348287466936209986250961624864423824505678935546994799746178611775584899563288040274339350625655521566745247912959715582155368905134418377083719084023366158691370126603000176567834982646122606586851587527371078667117338100870661353432527287890101025490320119633079670644196707116174319914125947737386272019325668255415874996411191510926212051042282321946008729506356724652949713986109980456537032488579883545920384182563915365351890745705511363046153480952882833217411262297593152213761310736366978271041242269297317029170704337607526856797048657750209843058290085053454488179410629377786006286212970139009154470773889904625518574620397574363362762913214130748078769492809950966777305417433910279620438767554398736400596878230260738223176352949579061462830315528292399201508465227609343563857334819812579183414528777865528656236880554962092162343218230377731452605656666217589266650955615423281110432817109951322398241915355340251822463933734956587357713059499911990216014526181821275299424850348718256743496202639289195967154182715129903023432365337308061151375443183206345589708708076107199953755315550619423102809665141219218101410097334707388389796481332984325525819590232806066870299427843597496621854787525405421693128910273797885464255315024641370897871116096803334236363311251768652690122359695282199771454565686474541739312375793678110441899768835762438090560001111302794601102348826216082650364961367649644399152527194934029923062195834021870540871550550084152208499215955839038356435028384662987911556688879093870080428828251803842461916012770619012836213008452526846421280162772010638151643717604974448279718371886931028305584093877542121535110526728651873169353058231560319294508762819236794209365882621397222252965836688936506917493511992897687118698017608406661396617883313253025208409408027966837921975761373331919250827201472922851975137753900634589279649558319211381220939531593291276916042341648877628806268266975998722748027293704024171879237404141307764723448039329)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2529435344557651205417638598729455035971168517594630,87863363079829078194090757568689190686260791954784183690430398345616905,36997383284371293782235707244551691,4331966777151479587148907540714623180302,305741019896759596738906630199072661012,20721134342739961807856332660203071829789325905876852254,123125231877737225759,2521395088601176248318687021396449200154801662074410,212686864563100137711684613937781186091,38802204917687013895478422843031132371426877,362235156680357439315000180267274346046,2967430405310508553880243159746167185710657,11579178916043575896161063061626552338537225795827812801963113356872,112499027213612539148865537311619870253998108058247081351618121,8369199392813455730207989323,8451637450077722649916710484,94768242275,21128776455212704648241279688700707174209080691231530716,571981259554734296991754831338201862268313620553634244900211841517191698288857245524199384116055011187597866473592942227464140,69907498015659915682935819313105,69235817621356081910089396625365,70580937397031036222988394536921,70580937397474190655024633323483,22068054008985422736050649892790236,271177440806128793928224904897704501213,227086119949183062808325560196907311046901635624083460681573807446917047492584,3375843485961997178385569942722997624419683077789959526135619455442116019036882477353377775,4594962857194877031280534015116224132627725361174402024467224156573941436080741533849907831237769964258137137405648311519543402488,212686864563096509901100008930368528377,171419581572273943528157882460512372459413748489352783634429,5296942206232921503295597444269240032898096863422322581502,266530579021719426558960397731397771263]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 25841141221520918253149681972304202255488120690868604916159882815962530406611551594749931154993639156374535044111471788309536108231279978323202826934884435364058577005956243601046289785840587166843786365071288316831078941050725931287779432932216260763076463758492438490555591654036729482306522721645607614158640024505747416072135562121009430838477652928266640044478714045555364214153495587202538706866492197853071470034667017027131163956553003343106379848338158276728196034034894453211519352212516435447845464583748259797906799873284512098475010649944620639616257165612066022715385337989699567298211266493939717144859691055873055931108358148463605380765640607355703202688016738035558574587864543649833695438403897751191522447011666292614526285455219791786682563383313035555157905685531133528372201421053128630952879495251001448911077264107037159929686439002567975157790109850880754580539335791111341869970149558225189741712039271025827315105091882808381128307663802207487002342534776181867063260181205287933073831467427732629051619440068599792101145064746238936641282043256823418140313222877216874672805895330861036793273617180764425210214305383174543092275519955410013146713820296161782546648325271308827463830651891986578651544191408225918074369101079636072839943202393135923713374363675773326191220244580815317039281507944952346341671239714932570514326550680822160697807532562638963969136254349786710179339051374420852826836990544355203157754348984300025822960368360339215744579676147343271916501309616572075789708918897905403469416865921793486799192487384102254462869025105763928368419951161039666409551623495001721989603799984375590347702583941444870508712578885609743033004580145252788706667920491807336594857358449267913931587911282446335335633708576262970445056153544575817782184490483683096165702173613561236439766414042989150740175549656100427982944309485365977517755751634496605192588411295215320432241070597893785233116171533336552684874772860613039712343376741053773171440748114839213838415072174994740274720948375408429464521649767400853657307417891976051133704242902331052445831672608636385580969765671163951418842477549533920934098669216040734367316427917233998962378681571134528355061919868234245563582552602328047220497400251508780789131093864808936074904588006845073436337656233967336828213018694558176598578012254927464734389868103434901560023390700326473829901840180711651646631489190043527058641324802848586114189061975611005774323317390171500525149603378652635186765505702165790544239374944359065386721819060047658161766622786302515774106548859652625604691146749329616630262595914041336165553892043906715672778195658974355033010086354410122397555153521766781418323785863655105043803744699684125387409568050207323762948116728655079219619961209396038597695498930782869068142500082797145839202495568132897291013408904299903057418524968606801952031376834626735253)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [70580937397621764607614309736558,5496745160676468170803675406447,271177359656683338692977124710313369712,22068044119972218018168023154040947,4732928873739685760496379831331410997449217984934557310607014249695963649402877363235736861480535799526391859856328540384756080900,24442983462457586809747188646730808072246567173,302790409756199321462746027604720534849541218577,171016477228976841759180617838366397257465014100244,85374812417503805733884641100555489375874628401213484415983897,302790409756199321462746027604720534849541218589,212681753306744706851605794430038614305,699390463299599408900692166252088106855891535895241379936958030115,50956115426719414766926802960424870823369547724704499546839402837329014948444086582,2463369306545899857330242542199544106758859063927095,960866083157786908860118726081225886270143510274711866,22149659016376295703516499542024508,395699163584813780756534679363022050802901867228930650886557294211512493793909837766982,38802234160702921163622904360303588893794631,3241577686449367679259173661438700964543116383223420421502962104236529376866537493028249935,1782070605671384283737543426035416886789950427101496558553202993198556201649288991514784828169618825552,3010979238090596686882192772780941244440913,111085526832618237363735417769863255645050247288905900257190228,1676255429109109260498482363024176711849967727086379352,21726775655647221797798236935659059828410030540101640262798059746837659846324806687893610061437326194072437493863695171498631413114985309469254133,306806014093868873568729236397474122205207634425,2513356828855418469146138589354800279886032642908667,11319152882541329125470329842236393965937071573901781252350272741887]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 16518692984469734669416848604461493946305242869368575617681611237904859035388611617629465731606778378612512440344891687838688751411836106437417470827954772004422024843706621688286336054727323019343488713023840938824699928338151348660400618423433125588643176097101610035099864421539338622196511441841256507450977377662883699401725259968946440758205268389243530826316338316699842923079069757193516341033766528372396383089867281461585402463660348890981620768592634468212194297672273028829794671168520527002046485582741141289777822615119387735619941020897841337380907098463287785815853648181200422085848508031401140305105528774567578397887532958223220971605231303659155431357743270097950790174910822336233143592139181526745812175134415130686886583797796345622889795793692605403988721095954350585478404507323294990898074362496775816831005989318274540929173853163186475258829932908067496733250392733824780318562036171978215187438383734709329255897166250383561464703907515227889632190491414658180862047469839093588217869335716566280395475340477041273258415504720991285494498431297462991031486181244287005328240662929468412808601028047422561600048674896768672585251142313992508066697715724582276258870969632682071345408357479524231932179308640983010720151271812415497786824192213104259576436035328011342376141631569735124606843605402224344744701688972150389972607106186941373785842692833532901983500873259428951216520525022958787564850628133324201896122462880036854003553229786449135001500254241621730824082559844859107631390255021616482465115599670269374865444882049347802757383476893987075390871903693696381319739307574486911259808314128804548660012435328192404136335245979129847221628221184868669757781212495388771977730858564890982988024559374530408589006337347679824680026400285887849113556903357579507243365548296781540745925337737123854814457264346637338322161444826981227220888518304670956877124085026250716437152804887865115486345384959696656957005632320570298296836907766779918961461825842341585991805488991328922815005808603158474952141890089995981910091052146997263098029063408069734558751799899211308497741589149218060776555478788830742057048083657375798777349050258172234221994585211740568148884500619033566258413166292465929386262961771489242438120078015151890074297451632638829440134706975149506186239077154205636167109983832563712023111200661700289415038649136615039581255773354805640276933544744274805389371095264116741145095632914412977182379519580992087944627901690392902154622999377411901972966272586844922953859763574735652033884790964558277829759274705813653195939722302534424545167064777633171655462555397416957610439868608435139911323119276273071967399492755770175881984150548595900532054546773705718921848039145338729870447318732968117608436100564952332548361192257182730586527754481570038073)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [323754181845714174380975965430200474695499449056717394588339242919494612023401178005060041633414884999609934187999826998831585405394068037,567164715066326928920753265366278735,32453915510864815857366645963203152,15100468696083334808849116681779845868161427033088827632533957779674068986397387612088205046931476506059374,1416320135954875291546990569475914690286876193421090190011177507122985828274777422020413755488562784299526321665710142373593364386624125801966197908021890,233962301564917945138728864939003323020,29856974723800339592255804840256147,74910434220073885225934301346853932751276954035010,172477532835062244841323091621024278457308290491216,2652194293902248754614042594684943826710208806164751008642341181348411349261683139387466463623317691640316683020448606468162429704267926446971,6447142100718721774919673182849882087545944615247124488022254918090816568140677,37451935259847126972841666473767798076547974,1417893019356705488810982111015670725495883381155507859803775893,372865897680736330224403075437774971860,528804429267223776993679060678845397,308768962809821606156657475602095009107030418393,2652194257680090516528955108804202288705531486672653341894583940275046853655923957710320273575064207669991063674776768525888973757070002201590,68633069144492316814301263507613570087872892775903515706756841466356085045757126844388530722763449338,572048285114074422783899482158994264154852272902882827764565473031166675344825083685512220575317124064155256108662927084594175]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 16740010098615577362760386107618837621688744279497466285071016764610818763342031399047801440342430588993723782468809239218688225251825003598995966849075399459985220495758579750400938288443327979155533309521256322521766547624982934404131810743730571073123230025014964699407500023419128669279438313237175025067508734595987942869806297510780378277605990047628595300115281313765818016953244706897297030511187696325737679270218479988951257361048898732206926811016483254775616222350734147980201755280408600776801099328705426479751647355371197792225059150248259515009225850303710274553128252943095698157082483643709348508978441293706575089914793597126075364739000902471162281388417148542034905055837706466778721820957087423286792197029815303811363045422306070585973327984486006552308191806512589195804957851024745093304712578746320543898930805129725282275819641038702771529908848139658146770973452481171088166925810508087026010064645852188782716722155782431425995212251543074801735526251791403578684606514033014528241777381468230203130704136910746273866149517394574640290348620651504617876328752329904183430462955284593908454942257461353056749835139526381199988170107393705433682671713504031692796332839230405899727058471861199426094296828060583123357603684499221231158048136953110252616927711803223398447492589950243239939859942934206359405409847520737536420252296210623834009143590408831924945567593178611962099977269927235945249929293046817942818003380251272905347683190385959933698670698046087238206553503309531746389835229743237183067498547988660951380585790551453614083937291697762396374088855309719821284616616631484078265214392797440725992314168202957377067291835189712713195842877129686491603296311192559364547578921826641828764782716076118545043025345113439921184356673656063530794777634193478987442631625038105229561607202234993032406972265407802454148670065728424332647769539926896766169318279684828081162832507406587107153622749007330927222548406878609433696140445854905818237563973359868038285812045765405869620542866472728607102556627619312299018209116974680010688417541082299925146000214045423562947213014017265162657146731268304317168115133456684010585027379110537754340724198714223826981535307530711094159605037238809395707487983968693718746718690576013086399324911159344057507134184841426937240003256516072978164711031368759785405705354699086818388213092493265112220872315830940147993426651088155048448088243008276389399206395688834778088256138973256979804321516705649612185104114719465902791694895339369530168989006363084669114052839117732583027577153631265386137750736871272254444325942255187311873183606911667346746572289901272412995283372422643056472488878841620271403273599778337340198676388592435918354863016476205535967727782945604203338405297458759718525928072986982500097802413123682825028555686637241147209596663824219408364)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [278528698444983048936386164960526919634233674670891431992698334159713117064290500365526079,39520774151088156052365230155053768883727960089931322581572619773781697282154745142648524432678082331323296138744917681352275763766361,22068044119972218288386199819527258,37971137020589743637643367998432446,27585225986602111447105068570649976,314450022877229077060603839123089073059649837385802568505533044080585129072207081221232923812113878873180320942621369930859123403789542843,1071362192529569384425900912617824908593395259654189252382371561966707556177237669490492994923597931083041196844539,6059912825749935114873763728353102477535244038494085713481303056405238378505725,180781417430832964104949135809165272575]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1050537163115918063131881608524273925856956306388953777193730721418480200036405872859303173167895611263878944212088804713033395095447016067953853431040855573409175667499421072146101589578240082675312377679520166741983480725806316871370817881515444981112954878400375724654246226058330333197429384940504704223845594579370131735400872595427174947005806459350949663893858755109430779462965856014577420450868618104255572433388109609877090283241879745549417198674140906229664060823916668729743814590449813395751148768164302423331773992290553297025336516792979267663353090675263686218479615273425082805748343321138330863737793132393516094081241631028593430959580071160063291172364776633786107991113005147960888636768364212758179703083754185163572083760435795308916121037478357359854374203316823621621766222915488408502542208718119958129880312748823629383057141896619708628537001438546732980632640232463822676805021467691790965576386631012733082176872990668568585440313023543753154018193708962329953477335228554377132633837350566896679848574270408308414524320642138123431602260690520252258785558028616342351020664775846991124839146550438975560207192499570713260575735000654079961103532188938734263286448389750267902094382624037345171322862235834716110004351520320231370704567383626425029979675679200246651242675822806195205492012106171502877826697050720584900114445684012734493659592662885548299746587289755576771506143142018477809814210178842790078826943738278473453638042335160283173244409735016116226038816649462836537283164862197077613207545983941724613812785996974885646210091118654743146505360348063048100421447658613762419268903605233007727682723177354453794620055650470259884634016258111599709154677473214220872775550925835561168422125435236777450420487254906562748200997077593445994843440148032766589499141670809938200658258399693004935286212569322458329108661102611488653478416750270131414006165933940297490713216986905809768274730952136075299420901988241800982317409970138310463182442086873056648674502668639909690586867598735744174566532986005992369616674242661351831285794548297723658240021577382536560018004361851959075695037626935263723726082105016726684366728548147793107090225717069299957487510339189822224668303778845974916116413190901179015937698637029943506347655986929267207742719263016541699199994929354228357451699287505592728702057325443236485172152325077117954012537692587803931017116015949656594531111316008572728518497441471080105304063244017176080246297499709191559747697450415999616400823203982105628944058998727092556460341201327020147498563695727813204086274079951710904180761424475030387899771566425835122384697850201926422192083364367118900178398437387246761995363657608661522507312371754975956913184499716105224106104902418457880754037142238648269947833882)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [80390663881311664796666471794736194827880965711581,120309333018770788673439553267944400649,2463369306513232750105832442453505226757634267391754,13364845814587690340936718302864637510997961252926511752976,571981259554734296991754831338201862271795004788346491579008466271861593031481723905544812069053804013452670983723329981097748,39520774151088125762072515407985551491031807298503647949955654998927021061499810694024554114041592388423857583602722679080640598615844,572046249545130850501603701011698744307417422545197841209908660669815683612018416507849351629773994724886549307581834299811629,571981259554734296991754831338201862268313620649975977575159729504487783315842630776052426120841513050197377434559808354232206,2814898161285816289026058168223756855519119,35977482434556397132400526019354019118557082,2918428407213271075424344846087652191414171,4686206429449544174895356885232616789510702603165431648203125403194409701933816560534432078876180981008019943427946916454556870618,242296205359018440521911143062380740343494405991329734941274225101427884869643729426182021745889104150865352318230309565818908756030623686621098715262908126279279830962076395128553551800302,1091203810557820248935685010441672965146404042437194198908230467404717602886945711383425452517975095565059342939098524121481672285942281504994925954561783037522824767712407753627710846852087838938193045503]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 660541177151147549325836440237121307481818934769872148112283107184731476751386219270766348228419442324177205524706853288880602640555744558945397061663795912421068454820576435093783119161339823308072103236693137881111476524011410223086664931359308857424208673639645989356504753602486603091238424769239690559454423799744066426961342788486897220868904465017840264637986240458742641541301320509608731347618692224769659809962888245059029684140212794623350806872389468811842327460317731857209763663457852296065567747920742170216187205225726584043514562408298949822315158149331518325863951267096864394480586477813361952012353305972033469159810657641962089826852733205744556531177278633395663320623238254365955604145260735337459528844556781059600812761954308116190173031195485247722438294305062305387063281921856323999493266696598320389435093330699463968309852399680664622132326038245491732519906587191052389101202608440145075462970735699125491165786112714912694026813315785612278416843466112422391383966901386238805284800064088717972048067608469982218175139817373193429571404319055277014554346152745882707808994441604181484148165563453984561421780750461297972742477980843961072651681262458227641333155730576747585597328252627661443241596609580248603018550919428618652850755504382528423912944246686927510676627217923523413415377511736458174868577678432903425570245001800713572648348625122720587584729039867141464380570376414126060847282375197475010833468893038810483010096976081809835954460971877845333730070692980707864014452023706891761453251272836035392356067537840438491092923358425536315731021130241361658807203500921649558013008214880552441010872455629235734816814757791303751418593806791957384268811216107771328053522349300049200679751792329891234258212661547038807185253970619652659425820313803877305235624614499737353144264457026171321649627774705156139415761790406644960850909043717718324059200514695834610695671864802676121113793999406964948958326297188286189233230842611193629371648834043154899311268586408424910572284369070547929197820916575748086862209461021402072994319383681654396790645359851575950062336493435842731253459166613680389499584373580989597382300984272194736388609457624315634239764524686883703977884463327219424285122218832397577586954688722769921812563770301278996799763455837472211640512908678748288536830165963909753382997444288695059256948058688627969934927672991897217715222958002736143191120089473258267846998805085649925800848485597919278898114400448121779542903871436762452681012896737973528125812914404975519334866623874595203258777161667738497747902474045162055688075076676029649513038669711879881068711438784068086579395285534370030430068400966791110379534475795219619886372763361378106661203072990257669506649895581508681526805779942355965029537432503059782142020896765490889774585)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2510084923373220425679951425082609582057528,70971839246825602969582473257216721520173873258122318130700489007184251106139883109275049147968121118832977104306413086781,40891873363220765341770689360472186,745381921771748464978691547244665941583890739371452546,24309140885626566414948164072607541318466513027,25077355765007836626340145109823725358828272141622730761493477641408073728518302232042655400742626653519422254681508040682981977449670795,71879661469590531770633382341124026403535439328880521069923017883511322796427413340165286542903746556363768013018519152780,581401307109997293569335017248247294769026604917053478150151353283718936110240096253707730187321577708123502469466192114460813,1439645311745662626605773311001067258067570790763824033844747086639045137640237352786714009771664553030617899939490591739664899566003048967848780992981135,11419359170177415023324205472219245207333808274,8424816769656063392543844500,38483127529870698006620053247521142109620054851447103502483262845200701748020023021790081706170978328412845877402,8523184948485110655304116424674575966330438845852018259660166135992151476187782249818903815504299088252616766923057309,8577362707005153064221000104812273435312423487348908248828595039422989343623590914409598431604765847258725880409729182,202841655281588201345772402837309005544285777453662796883771550899982125316399986744669001357681560636329944454580491109038082479275307542689,165362955629878604002873106333424352562295722516100864387236,2463368503615610914025252852891290871146131002337449,35536663516926800193920150494357682,2744207168724452118981776836178777470576823,11630833820201538984972891263516151454245883957361450486242123971816842353726965260097306725846863607117213411829247432268997409351248070,4391781955832158745288043059783068133576,356253467677401254324134727081488984265,3307912407904249249048401258698,9813313462074177831624325170201833363219523787,32453915548341516769867291525785804,850799778424018504806421792853970044975856381442607846683388192973,20652850136976803530162027312281346662580093836519909582,126764632968600561871,4536115777825355249546074106065,26773998929513734887185240662583507,26773998929514030035090420015409365,2923821084786264716932543426334345320835287,4912455596463262281318677260505,1017796328190263517451947214265233930009062609401260251,64483881953896301445110060851645995054836376600613647536728284,24621389435347596529836554104179475899935205598,32453915541088109462127916481751263,4823762425948994511411584960044858107229759677697936575557257597406925382466927602858281504097119257577327020147956315296381380834,583287600304443652028296862985169466606151497947373194711208379410342482667556324450278159502735388082676985069129295800150248,71879661469590678561269235453733281778967918092352646685616049221111732108282329796535658342583803610476238956100745013485,71879661469590531770633382341124026403535439328880521123849494842979931468920338932896869633360568867110441077471969388786,4823762425928818223718103047385068197253145582785162641097367758819317231575106712415329517766748725130736886572644381613673785593,20048242619462265095868817140880214923175812755938715899,212686865177129277234371778177322166524,4823762425959082659917972077719780645594263246298279874522005936930337007708158739946861361149095169782417112034932734716887017726,588838186760120556375159664717592123164565785225077656641680174797383774278070280143462314246295247440447632774737466681829632,4762839507845090441194192449158810745353395406057321015942670784270279241454628195013133565537209608795200502172849682713317320961,4474471028915524416574506031270906235321533659350848144314360691562109488668150274940247323998338561863423369472257975305480808710,20048215946388263435656073983938476744838397737595676939,71887843543191725796653633635232197202319315697849169651994966257524129031205690678341498864274611198097699288502455347470,2652184038201859976813589740749237833760433520223794843854107333844860710862988232245718735806073299447774054006243576148862653845179543431527,21724403329460610847078210564632196927300141334848706890158791670518398170159208102197205942476916609989923110495487829376108238112398586633365875,29856974723799454256633254908504465,39516261793208656955663276846206926535106747392093248886264089680619956412066223216513407996238097139537017014083964782324987310746099,588904074484591368426691913931750142526939680872317577327767076091826433081166832055606742927725652040185194745955556251511289,21726817788489262720285172935390109429384341414481946495302242272704230709150703908124013976524954756940583626961117310573083501672459554879810047]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 114859402684549568723461902503295752648995201371752610066790529558266250304843800662035011095298786352403422457333935945268275148594069915074954611037138567774150664404150542851433902467688439783305820052761031655887710340917481901291203841284452661714247626447771253530718193502993774498985712585655814580231506356273962248921809650126597829220307459929636432124541105417277908635785303575405700965000773112591615376021043127148096684450747119928307853330288844264795463073954167838776339014675125487937062076903033177120325903439953541426719319307033549113737631958147612191384747816737276164178310244661666638009488112165681440903000471604918228689164218498138465302080523761362793275435491431078398182183117618891849610379957468079526826950299317837801378964381532044314048866859168342703754549325452305860274884905461314675697157153463079574459961122426989314805837552634865600191259051617233883898463892393491848491041399493512039766338074141861409358126914253027801579850530997135063098794801754050046856178568932229456434878515136483377073662720629165682743731361387837072413872025589464537824051736173294691649997416062683739751359500862177127241198113270673490231921178843133857465271814039706156652532851102435020017473356644709631732921948737777628258175782232095265489180113796497613510069360340440862719983983254021997450089615527535325094221897762222360116257810263894120008700860478075375583846116594288192839041033573067743286963867410286727398076820729467587718958820344590776491183434388815201110934818981765139380320210131556392471324385539249901036120194331602228078270276503756683983064423350263151025100698306990457396183917149095257332391637878582808500185893455979349591407105483956620687109525191326943720132248289808810708852797368922391642745339626752263727643083401276464043071311139664577260980211825830423205032082903312490586809683756798570309831783795161279505795907508725424875768129623184603369159406200462285665115414206456399640647741428288934185981601630276645936519134997879169561288232749881143328084887604601280055118204354909026796946719985511559255248917133540326558827784405451935429167484512285942026978235266629180904549121490130068287028091991069212928366067164609666009947361447436003053162586044366822177893938434647823621365698772583393353433483747493997040320462181833945580544932516335720778541905332830974808247775873439267145371541375143480747227721021181655634353207976976273199855224858471234377305550819591891008058946815550154166091531064658500572916991396781911903555675576216338714459368591839042128702611287608506169118388089517375576801238228137396060600910395186077324935104454597275578670472625189078279825574011450691239869325054340713538607359797502716878221618575880334288637336050200734617743211682570934291405935800882650264762281591276864833586454762008342251197968427727270036065617918674124932154824826650449695231379981511758469434309385240567663159180456994417371615105653674020202828590383229638164137810483968068415249353031081362530706292074819355000)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [212686864880023667805880516603068525216,319628748785803685970302619973042213110735215260004875786260354260766129685831739494307286690989145579144824147101953019467045092037077691,4823762425928798520610545514799082725622108090348672943370642763367731621883275239242617412973174758533740254893267142931116042946,588838186758885636265028668138488024297762501129634481237573067419048766701204490850260687821338501811371594124703424994978715,24665990920427745792970289903944241071243275168,2967427747260402916223941404964564476472230,323717216609967135856212363417574529605379903154947463166199344902392398407073212726445959012504280820440907944657207240315692611486723014,323717216609967135856223445683031009262612671704377612682523819910607156448346700249601568347354279703092844944507383543721838591348943835,588838186758885636265028668138488028372830253731080986085411067164605906948693009412788571736341071737538795119821244705385436,177966312074941324009353261596644419398860671908508340386098631918419954345269907073272202029469317353769213233649575091954108912551403929127276882912,181450006979091444747634316875089816547,2652190215105496484670547407031230257571536670019748933198133393722343829028598956213188150610996828344781521420620046261899928259048354458609,117296702050541110955075405294264974621119327874038,10797845100376605115760221055555564323412695599218803364886644632568,39520562274717456861913568131706344658819060451422987221064668958239221590803236290654202299110987366416702659544804404776340465757183]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 326210197477524591515948682675039645533407662227972881474258218962382148527827296552039306365901624935841725099515485541192457877430786375871120010653030014570318444384952656262957975355177829570258712858632696171773965057011453492781057587094182583938016154529669568353124633966301977642347715008396405044965796707156418811949459251791954085474326831541094926264149976124467651082737263736262781694065308456728147967276744816316442310448197452386954789269914064485087840889316568185935982247885047385722839813926925586037332181339266097936280416129424602284027862567712797567442723090353925110886117623710778914018896091463011874396215950473596476467830138416113578052371149247942182171932931367559566724159011649822042668428518580388077851795232701530255773266318191618934622406603714502992033813806844352097135747323776715718818162644239873613245849478750563156134361049404939205469577158351406164908849361487313720091692638167355838430895888032741909963165898405214434932405314885595289496930360486980646151582482644598397130023743186012730446604200916385502816496371383447067344745048878808310540979047689594879438482462420284100669800915036205452893822542114761861004585569602865842157163957983403588834526352264170535176992851926913887440161503317175212831644019492139425888778460537249994298582395955185234839603348571447053415940128028217845712687612544055645842278439790156309228648149314011827026515720427687498644816610926164064870581020967781972498445336583821472675468058105142510490047958228591394945277374382808819374738998108684078795056045100452609884534345281833909365549898888095784859454495154280067707761259386819307208693865485709243038816367151870747967201306178665738447198348247695261083429939620746659478929329908567158705809751528794573906410222039666718599154407809392819831397161400121445990415727089052596724019219510690719436479098617289022093794322856201245371244801521748375005182080443589704075613549218591734703137715143882087597875274890826659332977457376750760825101695215924551492465021821296637869400174162422321389161830447214603335611283444121897954112839712367422589611474506743871104792758027129685989026798868456343899755451235198573139777821480731413916938944101334453115191200976321766177596776541228373266871573458472483046478029835372548523343953445976097515494572525073326776698554683822580473238320330948633555543499616761857417111045780316156266977490069066707659387712397930880805412862204454974342182843871734398057689366142633520409434112094156921031613441925874862483144938580336780099173775552244837737247226785067799001979945050444726905687356841521497183349740937529432165559200744085437190320636689951531338126919463525595724311961557429957040700114266955135971271728670801677901270735979919516073461309644753195068034552)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [4823762425928808372013990051727065910877187131873004628789448621592452961434330637768828420535664360437657702029860617925989346523,71879661469590531770633382341124026403535439328880521069923014870502489810820646698986363403223866827233154670281952963992,68478272203624509601632442225686476127900213437041687559567813331167412635982544918998846540539237164385334392587729087898,575782331375278376797540166826049721809386830901020063261912952237709933842571185044863197869216535567979188187985008750865819,3105563370014267535700221401822283528333427285973778630775744395380215361833748415356902536559176636202558677812284094139882851642780,68942299780097898284695649411185842431779186256495141508614573395515863439855024694066819500656453094658203848772574883229,70285929122958767875455119727153417512347574034868734683097846316232669504082816379081110014652788064901292638312111123870,588838186758885636265028669779193139598802506143283967264199977405973298614761737215230907587146743359276278849748060621352351,39516261793208656955663276846206925988227226968900355498101167442086785919119838264749106891240774024481122474651340906514093858467280,345609664141591724706827340594354826713,212686864563100137416446634566320369114,40242836246231619887554211526127068,71879661469590531770633382341124026403535439328880521069923018887847600458296335553891594256130373132740639127264041217504,21724396259500367357177462631857839083926832462561428237552908260770296177683913047735997984950223058210336635411229744474948533716263590449753599]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 14487353349495426878219753103435545262545628183211153485288948681257976241648160455268053449383397494874110101612667314198722695083609785088475438520771258439591552784394861900398598486711216817145288369407026606467149360721527896708004550322828904086559257530319458151863249890826215070110146645866488514822691368990014496150441805244833538516604001557746027508964510423831583622340456086863304686370347029111736212299636551762541911381744968272205633456098132158967246346932527194762929491256831798154009666691405392700784221935728673549924592283236258288643134194285539268721074890016533309717078281773370126946989213947870941893783189052672234017259868336135912897890921190581475987001901980235135603532617313337562253706158094063182254902660968701617541905648919429231698213882407706782603746303899073521260789163999175666129936865785627239833290987461100955731264069369850121969273676788224607322681881671347772926618928342384638816063371153939022232901341540344246194865199126299453822627384469428746402652238022503926025239070359315616036939069833065623723402684774349951753968325470953462771673164766508096244554426273714352062221530882820908878023538937769938824799486724251600914881791880531642425529287417118321420075122761798772077125891503211312904383454821533677942138787148404807294020639814165526554926500881376336871775059148947748230800244121025105004727080138552310283502062802307052360483033290906642674889547664358935533565449749083962171369277203407603847211897716221823042572667036098255598243702503062071114367791539165459690451835071547672606923847855781983047831007676807157714838920890598741887115224901487872371566993757468578335031367144412999409554162512820740199552718052255421184279221076571287596700353559801006989143286410259589511081497007704741121229777842385778282875848212789657332193366617919163128450712435530239170354940750031267627014857751373675760069960998167935787354716363693193958440387400256719837179675277167148372647684522295466231577412201612921692137414604538959605908037021010128448742855863091808364215468692093499172328065604967426781617888892691838259181171061621618862162469981395568296188997545262219651353215028335786966258221917999737516083943880206488112116745580321371123426398724382214660159594513616190382852470927441828535923052055903978086143049580210676870816676200165270630968618060659139236834946788387193660755182361565190817164182744011369605918876911331074151191952509211440399420606455047052796977961068748173975915164406467636919670855569422359168622178159275002982940877283819736996557693282018798921412521991035407544076209196266160566139079254008859754408755225815336176070821328185009041460111960885511551645495570016776093909073745552236494377609085738901240014133687776999494399453067233755311924062831023909915300712357796218437303204528204742641115691433457645544)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [38483127529870698006563012260505119127744909461327299600918986248785490791879437355346244505773700633049769816024]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 473 s15 11776 (Replay.Compact.unpack 473 11776 666236796744627945838718546946320555654521034092501227196275645840212654690336497262211298497828718600297144472337971046947918371776912486744463772084342075488492413584155972630737498533104266500255080322679386201081997288262784603914003763034120318784893931609638087563773702522607094950984515554046062913480250211966514566240492075919489117113929247254217950332349643946722025918315173372091308470761952063739424921822378839325957247338643673429358320034065444346780748188887444344685648140301902247360333717750172568975918845455372470853457390354671172349611919006835844739699074939486539448948146201935969459208923846597569898035229967425897390262333904268229839611396193651951558234493367148806820400636316804658255522624286181486204352784888542476518911973950958928387453098441469312651251522439081430329359498412818212708568109391102617752853845912284427021783067326378182765213306632442863431626719776402811600639990228302247428143926958967234775620757078240962785734417323539085421227448121692953574014471602503393793833879094867402279867589653876124382074949070042618839923154946816454478119191041934728167072073886789489461757668687723760393251812490887695667058207605709297554989874940311997867058268184059970360416802513074394881557011178118784762803278105959114012655507562038907844162692744358981667835845988329513963729863497175396822112668088046434267900726610204470291580435951167717074516213115813458306216925955751044706066364939244426149971413987608452252645436597128265243004378401641314511060063272631733043640001480024926040712390773219032316743578050298350402154977127228477204415829923328449145257988012659509841624906068887334047399716533955213687903363074269833651767050913975705542380828150998160474682909150064844601050864407334167393278816979198832026727780129795449037512963416258238923593975999959262727737364212274512947212039785029869694102554890689109498766464575703418214125727674364749984677788021020564242740213374142762821026154588740696584241106780812120709355305345994371721434644763048649545160151787351339475837798401387382986840780718958971282936907425557571892978780355659807958035604879805804484260939673585620347559399425669225756454219564761164809769272727480658614724586450385247241670412521781294645693359183130373215754867241944571777048214053662647387307153435090731599731762622544654736333704177112903546117667342751651105399720412324299423801260818863472427653877466050806917549175906189313623371479663575222693652390392229579968009336830854320199935579677079808043182787028673948602764943418824156523114176228832961526024892818812452342222630315245382144711871712)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 119410592268621897956933829693661592802903138817291949448118116129730862252648 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))) 12248
  rw [show get s16 12248 = 119410592268621897956933829693661592802903138817291949448118116129730862252648 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 119410592268621897956933829693661592802903138817291949448118116129730862252648)
    (b1 : f 1 = true)
    (b2 : f 2 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b15 : f 15 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b24 : f 24 = false)
    (b26 : f 26 = true)
    (b28 : f 28 = false)
    (b29 : f 29 = false)
    (b32 : f 32 = true)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b64 : f 64 = false)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b102 : f 102 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b128 : f 128 = false)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 119410592268621897956933829693661592802903138817291949448118116129730862252648 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (119410592268621897956933829693661592802903138817291949448118116129730862252648 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=31 ∨ z.val=40 ∨ z.val=45 ∨ z.val=48 ∨ z.val=53 ∨ z.val=56 ∨ z.val=58 ∨ z.val=65 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=128 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=181 ∨ z.val=205 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=256 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b15,b20,b22,b24,b26,b28,b29,b32,b49,b51,b61,b64,b65,b76,b77,b86,b90,b102,b112,b113,b125,b128] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have b2 : plus l z d 2 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 2 = true ↔ (∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 1 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j8.mpr trivial)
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
  have b15 : plus l z d 15 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j9.mpr trivial)
  have b20 : plus l z d 20 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j15.mp (eq.mp a))
  have b22 : plus l z d 22 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 21 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 21 0) (portPin (p:=z) (d:=d) (t:=l) hp 21 0 ins (by decide))
  have b24 : plus l z d 24 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 24 = true ↔ (∃ i,(z i).2.val=23 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j14.mp (eq.mp a))
  have b26 : plus l z d 26 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 25 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 25 0) (portPin (p:=z) (d:=d) (t:=l) hp 25 0 ins (by decide))
  have b28 : plus l z d 28 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 28 = true ↔ (∃ i,(z i).2.val=27 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 27 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j13.mp (eq.mp a))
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
    exact eq.mpr (j12.mpr trivial)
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
  have b64 : plus l z d 64 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 64 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j10.mp (eq.mp a))
  have b65 : plus l z d 65 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 0 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 0 1) (portPin (p:=z) (d:=d) (t:=l) hp 0 1 ins (by decide))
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
    exact Bool.eq_false_iff.mpr (fun a => j6.mp (eq.mp a))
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
  have b128 : plus l z d 128 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 128 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j11.mp (eq.mp a))
  exact block27 (plus l z d) result b1 b2 b3 b4 b12 b13 b15 b20 b22 b24 b26 b28 b29 b32 b49 b51 b61 b64 b65 b76 b77 b86 b90 b102 b112 b113 b125 b128
