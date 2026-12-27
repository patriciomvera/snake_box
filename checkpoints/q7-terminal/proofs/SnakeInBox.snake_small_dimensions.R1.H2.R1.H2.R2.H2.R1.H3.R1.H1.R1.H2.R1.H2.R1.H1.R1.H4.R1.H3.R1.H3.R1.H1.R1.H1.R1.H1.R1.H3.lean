import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
namespace Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4522433)) (.fork (leaf 4440547) (leaf 59929625501773))) (.fork (.fork (leaf 466329117457) (leaf 70926889590849)) (.fork (leaf 16084282273381965851) (.fork (leaf 128108474212521) (leaf 56007327))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 44562194537)) (.fork (leaf 68723570810925) (leaf 442166977231))) (.fork (.fork (leaf 56628540203047) (leaf 57842559)) (.fork (leaf 72022508068867) (.fork (leaf 62129454243881) (leaf 52615184480)))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(monoC true 18 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bothC h 51 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 7 14 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(monoC true 28 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (missingC h 47 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 97318524526761)) (.fork (leaf 16404059292234702979) (leaf 139104396091565))) (.fork (.fork (leaf 86322065858587) (leaf 792339658304644127970357018656)) (.fork (leaf 54516201) (.fork (leaf 132505178595529) (leaf 138005018271867))))) (.fork (.fork (.fork (leaf 130303738617901) (leaf 51004375112)) (.fork (leaf 1198399711211152762293703704676) (leaf 41206341687))) (.fork (.fork (leaf 434381398715) (leaf 21441080778755)) (.fork (leaf 141304358904001) (.fork (leaf 56318661) (leaf 689)))))) :=
  ⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (missingC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bothC h 26 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),⟨(monoC true 20 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 54225993848)) (.fork (leaf 55794309) (leaf 43219853397))) (.fork (.fork (leaf 440421933773) (leaf 38118957065)) (.fork (leaf 99509627953189) (.fork (leaf 4473219) (leaf 120409073868827))))) (.fork (.fork (.fork (leaf 56728311) (leaf 46732801187861)) (.fork (leaf 125909316427875) (leaf 54860307))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 139105066770555)) (.fork (leaf 124807926014083) (.fork (leaf 130307766132963) (leaf 452503003883)))))) :=
  ⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (missingC h 59 (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 6 (by decide)),(carry (bothC h 41 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (bothC h 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 601) (leaf 52828443)) (.fork (leaf 911196409186092210184163819568) (leaf 467537224469))) (.fork (.fork (leaf 85218258280467) (leaf 460020114175)) (.fork (leaf 673) (.fork (leaf 69823350956079) (leaf 54139323))))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 89618989211651)) (.fork (leaf 96211495673899) (leaf 455724622579))) (.fork (.fork (leaf 42817151055) (leaf 53598585)) (.fork (leaf 4506097) (.fork (leaf 470893077275) (leaf 132503030833321)))))) :=
  ⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(monoC true 1 1 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(incC true 24 49 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(incC true 19 38 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(monoC true 8 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(incC true 16 32 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(monoC true 5 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 136903762026649) (leaf 107213323526147)) (.fork (leaf 102815008776219) (leaf 54696447))) (.fork (.fork (leaf 58384681) (leaf 72020360486915)) (.fork (leaf 4489723) (.fork (leaf 51809779796) (leaf 55450203))))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 435992208065)) (.fork (leaf 57285435) (leaf 141304224686273))) (.fork (.fork (leaf 62125695672337) (leaf 56367819)) (.fork (leaf 106115691307167) (.fork (leaf 124801751244899) (leaf 54352341)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩⟩,⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(incC true 3 7 3 (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(monoC true 20 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(monoC true 9 6 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 62127843418129) (leaf 476933612333)) (.fork (leaf 70927023808577) (leaf 15976165094388424707))) (.fork (.fork (leaf 106115288719541) (leaf 43756789853)) (.fork (leaf 94018647187587) (.fork (leaf 53926305) (leaf 4538779))))) (.fork (.fork (.fork (leaf 48453926946) (leaf 129207851573347)) (.fork (leaf 450892194535) (leaf 4571561))) (.fork (.fork (leaf 139105067229307) (leaf 49796268086)) (.fork (leaf 4506083) (.fork (leaf 55220799) (leaf 70926889525313)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(incC true 30 61 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bothC h 45 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩,⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 15940131898786537499) (leaf 136905372803241)) (.fork (leaf 4440533) (leaf 66527500754985))) (.fork (.fork (leaf 55614063) (leaf 31339772813353)) (.fork (leaf 53565813) (.fork (leaf 57465681) (leaf 22541129293831))))) (.fork (.fork (.fork (leaf 107211712913411) (leaf 703197093815532109814848192524)) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819))) (.fork (.fork (leaf 120407060602907) (leaf 56548065)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 54663675) (leaf 732911281978543932467369525284)))))) :=
  ⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 2 (by decide)),⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(monoC true 21 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 51407077454)) (.fork (leaf 453979579121) (leaf 42334217707533))) (.fork (.fork (leaf 53205321) (leaf 1010214688548219814063071363096)) (.fork (leaf 461496689413) (.fork (leaf 106115691372719) (leaf 42686259806))))) (.fork (.fork (.fork (leaf 70927023349823) (leaf 444985893593)) (.fork (leaf 44535388905489) (.fork (leaf 100617059377319) (leaf 58203051)))) (.fork (.fork (leaf 132506789404841) (leaf 457201197817)) (.fork (leaf 136905641205941) (.fork (leaf 57662313) (leaf 140203907735727)))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (missingC h 38 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(incC true 9 19 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(monoC true 30 10 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(incC true 17 35 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4440475) (leaf 464852542219)) (.fork (leaf 48051224604) (leaf 127008828317795))) (.fork (.fork (leaf 137997233119323) (leaf 1049843277800734667185862017064)) (.fork (leaf 140204578660475) (.fork (leaf 50601672770) (leaf 1079557465668652625655670014100))))) (.fork (.fork (.fork (leaf 4972718) (leaf 53008689)) (.fork (leaf 57105189) (leaf 35737416622125))) (.fork (.fork (leaf 68727060930605) (leaf 15940171481205268579)) (.fork (leaf 56187573) (.fork (leaf 45636067449) (leaf 69823216672815)))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(monoC true 2 1 (by decide))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 443643552467) (leaf 58022805)) (.fork (leaf 53823291506) (leaf 641))) (.fork (.fork (leaf 128106594902153) (leaf 69827109511271)) (.fork (leaf 4588017) (.fork (leaf 22541129293829) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4456905) (leaf 16228415060087103611)) (.fork (leaf 4506093) (leaf 120406926319643))) (.fork (.fork (leaf 464449839883) (leaf 129207986053219)) (.fork (leaf 137997098901619) (.fork (leaf 52212482138) (leaf 437334549187)))))) :=
  ⟨⟨⟨⟨(incC true 8 16 5 (by decide +kernel)),(monoC true 29 10 (by decide))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(incC true 4 8 2 (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 141303956250817)) (.fork (leaf 76425118900227) (leaf 16516663028424859803))) (.fork (.fork (leaf 124801482776611) (leaf 4473335)) (.fork (leaf 100617059360903) (.fork (leaf 58399683) (leaf 85214097530891))))) (.fork (.fork (.fork (leaf 132506789388457) (leaf 458543538941)) (.fork (leaf 53959077) (leaf 99517816021045))) (.fork (.fork (leaf 101716972740661) (leaf 56908557)) (.fork (leaf 4424129) (.fork (leaf 48856629288) (leaf 55073325)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(incC true 18 37 6 (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(monoC true 13 6 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 58384761)) (.fork (leaf 140204713140347) (leaf 4555201))) (.fork (.fork (leaf 105015105871919) (leaf 16079778123998781467)) (.fork (leaf 101716973658265) (.fork (leaf 665) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172)) (.fork (leaf 52883652708) (.fork (leaf 455456154355) (leaf 35737953558581)))) (.fork (.fork (leaf 437603017411) (leaf 1228113899115955198964373258352)) (.fork (leaf 57449295) (.fork (leaf 106114751783085) (leaf 80823433846787)))))) :=
  ⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(endC h 59 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 4 8 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 86322065793051)) (.fork (leaf 56531679) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 54532587) (leaf 138004481663099)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 55401045) (leaf 615))))) (.fork (.fork (.fork (leaf 35736342732817) (leaf 822053845287203943693542785036)) (.fork (leaf 16516627844052246619) (leaf 1010224360840251973481320841240))) (.fork (.fork (leaf 139100905971885) (leaf 124801482793059)) (.fork (leaf 5014110) (.fork (leaf 54303183) (leaf 99517413531813)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),⟨(monoC true 15 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 58186665) (leaf 54494462076)) (.fork (leaf 457066963705) (leaf 645))) (.fork (.fork (leaf 53778831) (leaf 29140078370853)) (.fork (leaf 57645927) (.fork (leaf 569) (leaf 99509627953173))))) (.fork (.fork (.fork (leaf 4497955) (leaf 132507192058031)) (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107))) (.fork (.fork (leaf 129208120270947) (leaf 54876693)) (.fork (leaf 137997233119347) (.fork (leaf 58384717) (leaf 140204578857083)))))) :=
  ⟨⟨⟨⟨(monoC true 30 9 (by decide)),(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(incC true 22 44 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(monoC true 12 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 134705812644067)) (.fork (leaf 98416693764227) (leaf 55253571))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 57088803)) (.fork (leaf 16408510665058967587) (.fork (leaf 56171187) (leaf 45501833335))))) (.fork (.fork (.fork (leaf 443509318355) (leaf 1143928535060736335292688089166)) (.fork (leaf 58006419) (leaf 107211175518211))) (.fork (.fork (leaf 639) (leaf 4530727)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 16480616639220310139) (leaf 120407194820635)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 24 8 (by decide))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel)),⟨(monoC true 19 7 (by decide)),(carry (bothC h 58 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(incC true 8 16 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 46843117578) (leaf 58384685)) (.fork (leaf 72022507970563) (leaf 130304007577645))) (.fork (.fork (leaf 87421443301511) (leaf 454248047345)) (.fork (leaf 16228362279233740827) (.fork (leaf 138004616012003) (leaf 4473241))))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 124802288115811)) (.fork (leaf 445254361817) (.fork (leaf 58383297) (leaf 15971660945005240323)))) (.fork (.fork (leaf 55958169) (leaf 101717107974313)) (.fork (leaf 653) (.fork (leaf 53942691) (leaf 56628003282983)))))) :=
  ⟨⟨⟨⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel)),(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 6 (by decide +kernel)),⟨(monoC true 31 10 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 18 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 134705544077493) (leaf 4596271)) (.fork (leaf 56892171) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 129207851311203) (leaf 55056939)) (.fork (leaf 137996964552795) (.fork (leaf 1049843277800734667185996464168) (leaf 139105067163771))))) (.fork (.fork (.fork (leaf 452368769771) (leaf 911196409186092209084383756336)) (.fork (leaf 15935627749403353115) (leaf 132506789159081))) (.fork (.fork (leaf 56138415) (leaf 54122937)) (.fork (leaf 473980461859) (.fork (leaf 74225826193411) (leaf 4440493)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(incC true 14 28 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 5 (by decide)),(monoC true 8 3 (by decide))⟩,⟨(incC true 28 56 11 (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 57731273269289) (leaf 455590388467)) (.fork (leaf 25839664226311) (leaf 5218380))) (.fork (.fork (leaf 53582199) (leaf 470758843163)) (.fork (leaf 40133315338247) (.fork (leaf 106114751766697) (leaf 89620063739907))))) (.fork (.fork (.fork (leaf 16476099295160590435) (leaf 87421577486363)) (.fork (leaf 125909315919971) (leaf 46440415236))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 54680061)) (.fork (leaf 58384669) (.fork (leaf 72018749874179) (leaf 55433817)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel)),(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 3 (by decide)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(endC h 13 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 41877512257) (leaf 435857973953)) (.fork (leaf 57269049) (leaf 141304224751809))) (.fork (.fork (leaf 35737416605713) (leaf 56351433)) (.fork (leaf 113811198828687) (.fork (leaf 54335955) (leaf 4506063))))) (.fork (.fork (.fork (leaf 96218610196615) (leaf 476799378221)) (.fork (leaf 96218744414255) (leaf 70927023808625))) (.fork (.fork (leaf 55827081) (leaf 440690401997)) (.fork (leaf 136905641074869) (.fork (leaf 472369652513) (leaf 68725718491165)))))) :=
  ⟨⟨⟨⟨(carry (bothC h 31 (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(monoC true 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel)),⟨(monoC true 9 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 17 8 (by decide)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel)),⟨(incC true 27 55 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 132507191861423) (leaf 4489627)) (.fork (leaf 1109271653573446052925511303232) (leaf 48185458718))) (.fork (.fork (leaf 55024167) (leaf 1247920940039705221737177612408)) (.fork (leaf 140204578398331) (.fork (leaf 742796666782183246296282071052) (leaf 117110136316053))))) (.fork (.fork (.fork (leaf 452771472107) (leaf 467805692693)) (.fork (leaf 8246941245443) (leaf 141304358969537))) (.fork (.fork (leaf 26941189365777) (leaf 62129722466349)) (.fork (leaf 15935667331822084195) (.fork (leaf 681) (leaf 124805778268291)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(incC true 14 28 7 (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 475322802985) (leaf 4522493)) (.fork (leaf 55777923) (leaf 66524279119913))) (.fork (.fork (leaf 53746059) (leaf 99513654485043)) (.fork (leaf 136903761928345) (.fork (leaf 4440451) (leaf 16223910910703919227))))) (.fork (.fork (.fork (leaf 102814740209691) (leaf 56711925)) (.fork (leaf 47245819920) (leaf 133606032564323))) (.fork (.fork (leaf 137997098901611) (leaf 58384695)) (.fork (leaf 70927023825007) (.fork (leaf 66528037642343) (leaf 42414448713)))))) :=
  ⟨⟨⟨⟨(incC true 29 59 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 53401953) (leaf 1228113899115955196763739390064)) (.fork (leaf 80823165411331) (leaf 16512158879041675419))) (.fork (.fork (leaf 138004481728683) (leaf 56498907)) (.fork (leaf 124802288148579) (.fork (leaf 133) (leaf 54483429))))) (.fork (.fork (.fork (leaf 478410187567) (leaf 131403384971311)) (.fork (leaf 70926889590897) (leaf 55990941))) (.fork (.fork (leaf 106115288703145) (leaf 35738221977645)) (.fork (leaf 442032743119) (.fork (leaf 57826173) (leaf 91818415939715)))))) :=
  ⟨⟨⟨⟨(monoC true 4 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(incC true 31 62 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(incC true 7 14 4 (by decide +kernel)),⟨(monoC true 28 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 466194883345) (leaf 4456897)) (.fork (leaf 1193447346517305449837751713954) (leaf 139105066262651))) (.fork (.fork (leaf 4456873) (leaf 58384765)) (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 470624609051) (leaf 89619526868995))))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 102814874558491)) (.fork (leaf 58384657) (leaf 72020360470531))) (.fork (.fork (leaf 138004481400955) (leaf 51272843340)) (.fork (leaf 4440549) (.fork (leaf 55417431) (leaf 24740957921293)))))) :=
  ⟨⟨⟨⟨(incC true 23 47 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel)),⟨(incC true 26 52 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩,⟨(endC h 7 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),⟨(monoC true 15 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 53188935) (leaf 57252663)) (.fork (leaf 26941055115281) (leaf 120406925860891))) (.fork (.fork (leaf 16512123694669062235) (leaf 56335047)) (.fork (leaf 124801751228515) (.fork (leaf 5014111) (leaf 54319569))))) (.fork (.fork (.fork (leaf 62127843418185) (leaf 1242968575345848894931856703606)) (.fork (leaf 125906229502117) (.fork (leaf 476665144109) (leaf 54628696190)))) (.fork (.fork (leaf 55810695) (leaf 4473271)) (.fork (leaf 440556167885) (.fork (leaf 139104933028021) (leaf 472235418401)))))) :=
  ⟨⟨⟨⟨(monoC true 3 1 (by decide)),(monoC true 25 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),⟨(incC true 30 61 9 (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 17 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 6 13 4 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 51132995575837) (leaf 133606166782051)) (.fork (leaf 54893079) (leaf 137997233119339))) (.fork (.fork (leaf 140204578791547) (leaf 124808731320451)) (.fork (leaf 50467438656) (.fork (leaf 452637237995) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (leaf 467671458581) (leaf 26941189365801)) (.fork (leaf 136905775325399) (leaf 16404006515675783203))) (.fork (.fork (leaf 460154348287) (leaf 679)) (.fork (leaf 54155709) (.fork (leaf 4465183) (leaf 96210421899279)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),⟨(incC true 14 28 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(incC true 24 49 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(incC true 19 38 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 8 5 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 53689057392) (leaf 455858856691)) (.fork (leaf 43433863553039) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 42951385169) (leaf 66524816023605)) (.fork (leaf 4407683) (.fork (leaf 16476112489837125755) (leaf 102814740275227))))) (.fork (.fork (.fork (leaf 56695539) (leaf 54712833)) (.fork (leaf 137997233135739) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 100615985504407) (leaf 4440541)) (.fork (leaf 53385567) (.fork (leaf 16223858129850556443) (leaf 138004750229731)))))) :=
  ⟨⟨⟨⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(monoC true 22 6 (by decide)),(monoC true 11 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 4 2 (by decide)),⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4522393) (leaf 124801482776643)) (.fork (leaf 478275953455) (leaf 70927023743041))) (.fork (.fork (leaf 85214097530899) (leaf 55974555)) (.fork (leaf 441898509007) (.fork (leaf 57809787) (leaf 466060649233))))) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 133605898084451)) (.fork (leaf 451026428647) (leaf 4473337))) (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 58384753)) (.fork (leaf 139105067032699) (.fork (leaf 124807791796355) (leaf 50064736314)))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩,⟨(incC true 31 62 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,⟨(incC true 7 14 3 (by decide +kernel)),⟨(monoC true 28 8 (by decide)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,⟨(incC true 13 26 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 55237185)) (.fork (leaf 40266702889) (leaf 52642485))) (.fork (.fork (leaf 57072417) (leaf 136904835670185)) (.fork (leaf 56154801) (.fork (leaf 45099130993) (leaf 443375084243))))) (.fork (.fork (.fork (leaf 57990033) (leaf 1257824460501553204927940493436)) (.fork (leaf 53286355050) (.fork (leaf 55630449) (leaf 5218508)))) (.fork (.fork (leaf 66524279136309) (leaf 119311307448473)) (.fork (leaf 107212249784323) (.fork (leaf 1218209169838954549289179250796) (leaf 87421577420827)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,⟨(carry (bothC h 19 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 6 (by decide)),⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(monoC true 29 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),⟨(monoC true 16 7 (by decide)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 127008827564131) (leaf 72019286745091)) (.fork (leaf 4440571) (leaf 454113813233))) (.fork (.fork (leaf 625) (leaf 767577834835439091427274276902)) (.fork (leaf 1178586625400023222798062420060) (.fork (leaf 92919001325703) (leaf 461630923525))))) (.fork (.fork (.fork (leaf 673482905652448238364382052364) (leaf 445120127705)) (.fork (leaf 127005338443943) (leaf 58219437))) (.fork (.fork (leaf 96211495673871) (leaf 136904835915945)) (.fork (leaf 30239724216359) (.fork (leaf 139104664461493) (leaf 4563499)))))) :=
  ⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 56875785)) (.fork (leaf 1109271653573455062323789299776) (leaf 46734412161093))) (.fork (.fork (leaf 133606435217507) (leaf 55040553)) (.fork (leaf 137996964618331) (.fork (leaf 72018481422339) (leaf 138005018534011))))) (.fork (.fork (.fork (leaf 125908377215173) (leaf 4440501)) (.fork (leaf 62125695688749) (leaf 86322064891931))) (.fork (.fork (leaf 106115557138605) (leaf 46173003905)) (.fork (leaf 443777786579) (.fork (leaf 58039191) (leaf 53762445)))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 6 (by decide +kernel)),⟨(monoC true 29 11 (by decide)),(monoC true 6 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 57629541) (leaf 99509896421429)) (.fork (leaf 4465183) (leaf 120406926254107))) (.fork (.fork (leaf 464584073995) (leaf 47380054034)) (.fork (leaf 125909316690019) (.fork (leaf 54843921) (leaf 137997098901595))))) (.fork (.fork (.fork (leaf 58384705) (leaf 72020360585219)) (.fork (leaf 62129454243913) (leaf 633))) (.fork (.fork (leaf 110512261243017) (leaf 437468783299)) (.fork (leaf 89619258433539) (.fork (leaf 51129505521691) (leaf 62129856897071)))))) :=
  ⟨⟨⟨⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 7 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),⟨(monoC true 12 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(endC h 31 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 17, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 16408563441617887363) (leaf 132507057823917)) (.fork (leaf 87421711769627) (leaf 56515293))) (.fork (.fork (leaf 1105924) (leaf 54499815)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 7129) (leaf 85218258296859))))) (.fork (.fork (.fork (leaf 136904835899561) (leaf 458677773053)) (.fork (leaf 106115288703129) (.fork (leaf 33538661785629) (leaf 53975463)))) (.fork (.fork (leaf 473711993635) (leaf 138003542139035)) (.fork (leaf 56924943) (.fork (leaf 4489665) (leaf 4473257)))))) :=
  ⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel)),⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩⟩⟩,⟨⟨(incC true 28 56 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 9 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4522433)) (.fork (leaf 4440547) (leaf 59929625501773))) (.fork (.fork (leaf 466329117457) (leaf 70926889590849)) (.fork (leaf 16084282273381965851) (.fork (leaf 128108474212521) (leaf 56007327))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 44562194537)) (.fork (leaf 68723570810925) (leaf 442166977231))) (.fork (.fork (leaf 56628540203047) (leaf 57842559)) (.fork (leaf 72022508068867) (.fork (leaf 62129454243881) (leaf 52615184480)))))) (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 97318524526761)) (.fork (leaf 16404059292234702979) (leaf 139104396091565))) (.fork (.fork (leaf 86322065858587) (leaf 792339658304644127970357018656)) (.fork (leaf 54516201) (.fork (leaf 132505178595529) (leaf 138005018271867))))) (.fork (.fork (.fork (leaf 130303738617901) (leaf 51004375112)) (.fork (leaf 1198399711211152762293703704676) (leaf 41206341687))) (.fork (.fork (leaf 434381398715) (leaf 21441080778755)) (.fork (leaf 141304358904001) (.fork (leaf 56318661) (leaf 689))))))) (.fork (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 54225993848)) (.fork (leaf 55794309) (leaf 43219853397))) (.fork (.fork (leaf 440421933773) (leaf 38118957065)) (.fork (leaf 99509627953189) (.fork (leaf 4473219) (leaf 120409073868827))))) (.fork (.fork (.fork (leaf 56728311) (leaf 46732801187861)) (.fork (leaf 125909316427875) (leaf 54860307))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 139105066770555)) (.fork (leaf 124807926014083) (.fork (leaf 130307766132963) (leaf 452503003883)))))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 52828443)) (.fork (leaf 911196409186092210184163819568) (leaf 467537224469))) (.fork (.fork (leaf 85218258280467) (leaf 460020114175)) (.fork (leaf 673) (.fork (leaf 69823350956079) (leaf 54139323))))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 89618989211651)) (.fork (leaf 96211495673899) (leaf 455724622579))) (.fork (.fork (leaf 42817151055) (leaf 53598585)) (.fork (leaf 4506097) (.fork (leaf 470893077275) (leaf 132503030833321)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136903762026649) (leaf 107213323526147)) (.fork (leaf 102815008776219) (leaf 54696447))) (.fork (.fork (leaf 58384681) (leaf 72020360486915)) (.fork (leaf 4489723) (.fork (leaf 51809779796) (leaf 55450203))))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 435992208065)) (.fork (leaf 57285435) (leaf 141304224686273))) (.fork (.fork (leaf 62125695672337) (leaf 56367819)) (.fork (leaf 106115691307167) (.fork (leaf 124801751244899) (leaf 54352341)))))) (.fork (.fork (.fork (.fork (leaf 62127843418129) (leaf 476933612333)) (.fork (leaf 70927023808577) (leaf 15976165094388424707))) (.fork (.fork (leaf 106115288719541) (leaf 43756789853)) (.fork (leaf 94018647187587) (.fork (leaf 53926305) (leaf 4538779))))) (.fork (.fork (.fork (leaf 48453926946) (leaf 129207851573347)) (.fork (leaf 450892194535) (leaf 4571561))) (.fork (.fork (leaf 139105067229307) (leaf 49796268086)) (.fork (leaf 4506083) (.fork (leaf 55220799) (leaf 70926889525313))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15940131898786537499) (leaf 136905372803241)) (.fork (leaf 4440533) (leaf 66527500754985))) (.fork (.fork (leaf 55614063) (leaf 31339772813353)) (.fork (leaf 53565813) (.fork (leaf 57465681) (leaf 22541129293831))))) (.fork (.fork (.fork (leaf 107211712913411) (leaf 703197093815532109814848192524)) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819))) (.fork (.fork (leaf 120407060602907) (leaf 56548065)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 54663675) (leaf 732911281978543932467369525284)))))) (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 51407077454)) (.fork (leaf 453979579121) (leaf 42334217707533))) (.fork (.fork (leaf 53205321) (leaf 1010214688548219814063071363096)) (.fork (leaf 461496689413) (.fork (leaf 106115691372719) (leaf 42686259806))))) (.fork (.fork (.fork (leaf 70927023349823) (leaf 444985893593)) (.fork (leaf 44535388905489) (.fork (leaf 100617059377319) (leaf 58203051)))) (.fork (.fork (leaf 132506789404841) (leaf 457201197817)) (.fork (leaf 136905641205941) (.fork (leaf 57662313) (leaf 140203907735727))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440475) (leaf 464852542219)) (.fork (leaf 48051224604) (leaf 127008828317795))) (.fork (.fork (leaf 137997233119323) (leaf 1049843277800734667185862017064)) (.fork (leaf 140204578660475) (.fork (leaf 50601672770) (leaf 1079557465668652625655670014100))))) (.fork (.fork (.fork (leaf 4972718) (leaf 53008689)) (.fork (leaf 57105189) (leaf 35737416622125))) (.fork (.fork (leaf 68727060930605) (leaf 15940171481205268579)) (.fork (leaf 56187573) (.fork (leaf 45636067449) (leaf 69823216672815)))))) (.fork (.fork (.fork (.fork (leaf 443643552467) (leaf 58022805)) (.fork (leaf 53823291506) (leaf 641))) (.fork (.fork (leaf 128106594902153) (leaf 69827109511271)) (.fork (leaf 4588017) (.fork (leaf 22541129293829) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4456905) (leaf 16228415060087103611)) (.fork (leaf 4506093) (leaf 120406926319643))) (.fork (.fork (leaf 464449839883) (leaf 129207986053219)) (.fork (leaf 137997098901619) (.fork (leaf 52212482138) (leaf 437334549187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 141303956250817)) (.fork (leaf 76425118900227) (leaf 16516663028424859803))) (.fork (.fork (leaf 124801482776611) (leaf 4473335)) (.fork (leaf 100617059360903) (.fork (leaf 58399683) (leaf 85214097530891))))) (.fork (.fork (.fork (leaf 132506789388457) (leaf 458543538941)) (.fork (leaf 53959077) (leaf 99517816021045))) (.fork (.fork (leaf 101716972740661) (leaf 56908557)) (.fork (leaf 4424129) (.fork (leaf 48856629288) (leaf 55073325)))))) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 58384761)) (.fork (leaf 140204713140347) (leaf 4555201))) (.fork (.fork (leaf 105015105871919) (leaf 16079778123998781467)) (.fork (leaf 101716973658265) (.fork (leaf 665) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172)) (.fork (leaf 52883652708) (.fork (leaf 455456154355) (leaf 35737953558581)))) (.fork (.fork (leaf 437603017411) (leaf 1228113899115955198964373258352)) (.fork (leaf 57449295) (.fork (leaf 106114751783085) (leaf 80823433846787)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 86322065793051)) (.fork (leaf 56531679) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 54532587) (leaf 138004481663099)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 55401045) (leaf 615))))) (.fork (.fork (.fork (leaf 35736342732817) (leaf 822053845287203943693542785036)) (.fork (leaf 16516627844052246619) (leaf 1010224360840251973481320841240))) (.fork (.fork (leaf 139100905971885) (leaf 124801482793059)) (.fork (leaf 5014110) (.fork (leaf 54303183) (leaf 99517413531813)))))) (.fork (.fork (.fork (.fork (leaf 58186665) (leaf 54494462076)) (.fork (leaf 457066963705) (leaf 645))) (.fork (.fork (leaf 53778831) (leaf 29140078370853)) (.fork (leaf 57645927) (.fork (leaf 569) (leaf 99509627953173))))) (.fork (.fork (.fork (leaf 4497955) (leaf 132507192058031)) (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107))) (.fork (.fork (leaf 129208120270947) (leaf 54876693)) (.fork (leaf 137997233119347) (.fork (leaf 58384717) (leaf 140204578857083))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 134705812644067)) (.fork (leaf 98416693764227) (leaf 55253571))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 57088803)) (.fork (leaf 16408510665058967587) (.fork (leaf 56171187) (leaf 45501833335))))) (.fork (.fork (.fork (leaf 443509318355) (leaf 1143928535060736335292688089166)) (.fork (leaf 58006419) (leaf 107211175518211))) (.fork (.fork (leaf 639) (leaf 4530727)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 16480616639220310139) (leaf 120407194820635)))))) (.fork (.fork (.fork (.fork (leaf 46843117578) (leaf 58384685)) (.fork (leaf 72022507970563) (leaf 130304007577645))) (.fork (.fork (leaf 87421443301511) (leaf 454248047345)) (.fork (leaf 16228362279233740827) (.fork (leaf 138004616012003) (leaf 4473241))))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 124802288115811)) (.fork (leaf 445254361817) (.fork (leaf 58383297) (leaf 15971660945005240323)))) (.fork (.fork (leaf 55958169) (leaf 101717107974313)) (.fork (leaf 653) (.fork (leaf 53942691) (leaf 56628003282983)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134705544077493) (leaf 4596271)) (.fork (leaf 56892171) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 129207851311203) (leaf 55056939)) (.fork (leaf 137996964552795) (.fork (leaf 1049843277800734667185996464168) (leaf 139105067163771))))) (.fork (.fork (.fork (leaf 452368769771) (leaf 911196409186092209084383756336)) (.fork (leaf 15935627749403353115) (leaf 132506789159081))) (.fork (.fork (leaf 56138415) (leaf 54122937)) (.fork (leaf 473980461859) (.fork (leaf 74225826193411) (leaf 4440493)))))) (.fork (.fork (.fork (.fork (leaf 57731273269289) (leaf 455590388467)) (.fork (leaf 25839664226311) (leaf 5218380))) (.fork (.fork (leaf 53582199) (leaf 470758843163)) (.fork (leaf 40133315338247) (.fork (leaf 106114751766697) (leaf 89620063739907))))) (.fork (.fork (.fork (leaf 16476099295160590435) (leaf 87421577486363)) (.fork (leaf 125909315919971) (leaf 46440415236))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 54680061)) (.fork (leaf 58384669) (.fork (leaf 72018749874179) (leaf 55433817))))))) (.fork (.fork (.fork (.fork (.fork (leaf 41877512257) (leaf 435857973953)) (.fork (leaf 57269049) (leaf 141304224751809))) (.fork (.fork (leaf 35737416605713) (leaf 56351433)) (.fork (leaf 113811198828687) (.fork (leaf 54335955) (leaf 4506063))))) (.fork (.fork (.fork (leaf 96218610196615) (leaf 476799378221)) (.fork (leaf 96218744414255) (leaf 70927023808625))) (.fork (.fork (leaf 55827081) (leaf 440690401997)) (.fork (leaf 136905641074869) (.fork (leaf 472369652513) (leaf 68725718491165)))))) (.fork (.fork (.fork (.fork (leaf 132507191861423) (leaf 4489627)) (.fork (leaf 1109271653573446052925511303232) (leaf 48185458718))) (.fork (.fork (leaf 55024167) (leaf 1247920940039705221737177612408)) (.fork (leaf 140204578398331) (.fork (leaf 742796666782183246296282071052) (leaf 117110136316053))))) (.fork (.fork (.fork (leaf 452771472107) (leaf 467805692693)) (.fork (leaf 8246941245443) (leaf 141304358969537))) (.fork (.fork (leaf 26941189365777) (leaf 62129722466349)) (.fork (leaf 15935667331822084195) (.fork (leaf 681) (leaf 124805778268291)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 475322802985) (leaf 4522493)) (.fork (leaf 55777923) (leaf 66524279119913))) (.fork (.fork (leaf 53746059) (leaf 99513654485043)) (.fork (leaf 136903761928345) (.fork (leaf 4440451) (leaf 16223910910703919227))))) (.fork (.fork (.fork (leaf 102814740209691) (leaf 56711925)) (.fork (leaf 47245819920) (leaf 133606032564323))) (.fork (.fork (leaf 137997098901611) (leaf 58384695)) (.fork (leaf 70927023825007) (.fork (leaf 66528037642343) (leaf 42414448713)))))) (.fork (.fork (.fork (.fork (leaf 53401953) (leaf 1228113899115955196763739390064)) (.fork (leaf 80823165411331) (leaf 16512158879041675419))) (.fork (.fork (leaf 138004481728683) (leaf 56498907)) (.fork (leaf 124802288148579) (.fork (leaf 133) (leaf 54483429))))) (.fork (.fork (.fork (leaf 478410187567) (leaf 131403384971311)) (.fork (leaf 70926889590897) (leaf 55990941))) (.fork (.fork (leaf 106115288703145) (leaf 35738221977645)) (.fork (leaf 442032743119) (.fork (leaf 57826173) (leaf 91818415939715))))))) (.fork (.fork (.fork (.fork (.fork (leaf 466194883345) (leaf 4456897)) (.fork (leaf 1193447346517305449837751713954) (leaf 139105066262651))) (.fork (.fork (leaf 4456873) (leaf 58384765)) (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 470624609051) (leaf 89619526868995))))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 102814874558491)) (.fork (leaf 58384657) (leaf 72020360470531))) (.fork (.fork (leaf 138004481400955) (leaf 51272843340)) (.fork (leaf 4440549) (.fork (leaf 55417431) (leaf 24740957921293)))))) (.fork (.fork (.fork (.fork (leaf 53188935) (leaf 57252663)) (.fork (leaf 26941055115281) (leaf 120406925860891))) (.fork (.fork (leaf 16512123694669062235) (leaf 56335047)) (.fork (leaf 124801751228515) (.fork (leaf 5014111) (leaf 54319569))))) (.fork (.fork (.fork (leaf 62127843418185) (leaf 1242968575345848894931856703606)) (.fork (leaf 125906229502117) (.fork (leaf 476665144109) (leaf 54628696190)))) (.fork (.fork (leaf 55810695) (leaf 4473271)) (.fork (leaf 440556167885) (.fork (leaf 139104933028021) (leaf 472235418401))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51132995575837) (leaf 133606166782051)) (.fork (leaf 54893079) (leaf 137997233119339))) (.fork (.fork (leaf 140204578791547) (leaf 124808731320451)) (.fork (leaf 50467438656) (.fork (leaf 452637237995) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (leaf 467671458581) (leaf 26941189365801)) (.fork (leaf 136905775325399) (leaf 16404006515675783203))) (.fork (.fork (leaf 460154348287) (leaf 679)) (.fork (leaf 54155709) (.fork (leaf 4465183) (leaf 96210421899279)))))) (.fork (.fork (.fork (.fork (leaf 53689057392) (leaf 455858856691)) (.fork (leaf 43433863553039) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 42951385169) (leaf 66524816023605)) (.fork (leaf 4407683) (.fork (leaf 16476112489837125755) (leaf 102814740275227))))) (.fork (.fork (.fork (leaf 56695539) (leaf 54712833)) (.fork (leaf 137997233135739) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 100615985504407) (leaf 4440541)) (.fork (leaf 53385567) (.fork (leaf 16223858129850556443) (leaf 138004750229731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522393) (leaf 124801482776643)) (.fork (leaf 478275953455) (leaf 70927023743041))) (.fork (.fork (leaf 85214097530899) (leaf 55974555)) (.fork (leaf 441898509007) (.fork (leaf 57809787) (leaf 466060649233))))) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 133605898084451)) (.fork (leaf 451026428647) (leaf 4473337))) (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 58384753)) (.fork (leaf 139105067032699) (.fork (leaf 124807791796355) (leaf 50064736314)))))) (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 55237185)) (.fork (leaf 40266702889) (leaf 52642485))) (.fork (.fork (leaf 57072417) (leaf 136904835670185)) (.fork (leaf 56154801) (.fork (leaf 45099130993) (leaf 443375084243))))) (.fork (.fork (.fork (leaf 57990033) (leaf 1257824460501553204927940493436)) (.fork (leaf 53286355050) (.fork (leaf 55630449) (leaf 5218508)))) (.fork (.fork (leaf 66524279136309) (leaf 119311307448473)) (.fork (leaf 107212249784323) (.fork (leaf 1218209169838954549289179250796) (leaf 87421577420827)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127008827564131) (leaf 72019286745091)) (.fork (leaf 4440571) (leaf 454113813233))) (.fork (.fork (leaf 625) (leaf 767577834835439091427274276902)) (.fork (leaf 1178586625400023222798062420060) (.fork (leaf 92919001325703) (leaf 461630923525))))) (.fork (.fork (.fork (leaf 673482905652448238364382052364) (leaf 445120127705)) (.fork (leaf 127005338443943) (leaf 58219437))) (.fork (.fork (leaf 96211495673871) (leaf 136904835915945)) (.fork (leaf 30239724216359) (.fork (leaf 139104664461493) (leaf 4563499)))))) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 56875785)) (.fork (leaf 1109271653573455062323789299776) (leaf 46734412161093))) (.fork (.fork (leaf 133606435217507) (leaf 55040553)) (.fork (leaf 137996964618331) (.fork (leaf 72018481422339) (leaf 138005018534011))))) (.fork (.fork (.fork (leaf 125908377215173) (leaf 4440501)) (.fork (leaf 62125695688749) (leaf 86322064891931))) (.fork (.fork (leaf 106115557138605) (leaf 46173003905)) (.fork (leaf 443777786579) (.fork (leaf 58039191) (leaf 53762445))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57629541) (leaf 99509896421429)) (.fork (leaf 4465183) (leaf 120406926254107))) (.fork (.fork (leaf 464584073995) (leaf 47380054034)) (.fork (leaf 125909316690019) (.fork (leaf 54843921) (leaf 137997098901595))))) (.fork (.fork (.fork (leaf 58384705) (leaf 72020360585219)) (.fork (leaf 62129454243913) (leaf 633))) (.fork (.fork (leaf 110512261243017) (leaf 437468783299)) (.fork (leaf 89619258433539) (.fork (leaf 51129505521691) (leaf 62129856897071)))))) (.fork (.fork (.fork (.fork (leaf 16408563441617887363) (leaf 132507057823917)) (.fork (leaf 87421711769627) (leaf 56515293))) (.fork (.fork (leaf 1105924) (leaf 54499815)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 7129) (leaf 85218258296859))))) (.fork (.fork (.fork (leaf 136904835899561) (leaf 458677773053)) (.fork (leaf 106115288703129) (.fork (leaf 33538661785629) (leaf 53975463)))) (.fork (.fork (leaf 473711993635) (leaf 138003542139035)) (.fork (leaf 56924943) (.fork (leaf 4489665) (leaf 4473257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨bLLLLL h ori sub fit,bLLLLR h ori sub fit⟩,⟨bLLLRL h ori sub fit,bLLLRR h ori sub fit⟩⟩,⟨⟨bLLRLL h ori sub fit,bLLRLR h ori sub fit⟩,⟨bLLRRL h ori sub fit,bLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRLLL h ori sub fit,bLRLLR h ori sub fit⟩,⟨bLRLRL h ori sub fit,bLRLRR h ori sub fit⟩⟩,⟨⟨bLRRLL h ori sub fit,bLRRLR h ori sub fit⟩,⟨bLRRRL h ori sub fit,bLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLLLL h ori sub fit,bRLLLR h ori sub fit⟩,⟨bRLLRL h ori sub fit,bRLLRR h ori sub fit⟩⟩,⟨⟨bRLRLL h ori sub fit,bRLRLR h ori sub fit⟩,⟨bRLRRL h ori sub fit,bRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRLLL h ori sub fit,bRRLLR h ori sub fit⟩,⟨bRRLRL h ori sub fit,bRRLRR h ori sub fit⟩⟩,⟨⟨bRRRLL h ori sub fit,bRRRLR h ori sub fit⟩,⟨bRRRRL h ori sub fit,bRRRRR h ori sub fit⟩⟩⟩⟩⟩
def a0 : List Nat := [185757470720,984185451792022408108281879,120139825651606370488345,868114404225655702935146573,534221407311680038392765505966542939,955101107435453978611814,958347734392426859696231,1611688953327247546187051329411645689663601,14383355602767986,534321333802631031659700676024438918,127596536630518583437,116292382422731106390158,8451416384296620163979120785,8451416384296690532723298451,559878120757257931113495510918467763,534221862873614495412706668844257467,147384471750,8212023098997335974059544783,8151540208379026496130224336,8313575523995877288760840410,3822993396831870252159535780059,36775956700,45366939869,49125495006,51810177247,53957923040,55568732385,56105668834,57179541731,59327287524,62548906213,64696652006,66307461351,66844397800,68992143593,170744811754,968393193505261845844203,971639856491031745892588,1901354979566,1907260625135,127989809984170758385,15624128417435900,15575371702440189,1038482444534174224814336,8451416384314775299976958236,303476245283290184458277153,955101557795416715661602,1761687081261,534384122154074030099481116688617777,120541450547,146312696116,148996395317,147384996150,955102134256169019085111,54766539065,534159391467471997982514159439417662,118260847290719539520,121467608145554379078,117432083801528930643,281815159004974887521045105129060307302,4377205961605675264886958593551009681771,11010154433925007728296008676029152534385249456906875015542,252573684006177816238196290913606439287,4480886232054729194745670454484584731000,8153984033592630577723019643,106551312390378831843708,148461097341,150606221694,1840079802751,959924146214113622600290689,65422842598988545315969398051202,66294352386645453029498381504902,66512229833559679957880627368327,3644632100508856551023087980936,15324652449206668,1797660381583,1803565961616,15320253865824657,1031704150026294503215508,1798198038937,1798735696287,126769088193474859425,567164715057864448183450861143331236,1846523040165,1852427899303,121503641340619854248,1834710438313,15478992077164972,1028742545615871454319023,1025495918658898573234608,1022249291701925692150193,15223485031092658,14682453367886260,14682447462109623,281811021314183953288591506789509632440,337644682622688423273093138116352283065,121467801659600867770,36711301405308683740432906522777024030937543,15474204284391880,15421421283807689,123125328636371276239,69235813989854400959545846600145,119089606531404501458,126764729727234609619,38682501290526603175637321275183071092642265,4721985020816235739213540194724495856093,1051739546661867618931169,567179788214572678761046820105851369,1051739511868956834992619,15025548778312172,8536047980341835442569941487,36696158793412051756081291345795801558389246,148458738175]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 20620756010061791365254665147796969515145821002944977270942769744815090344046923701506833318739566083024919090651484286489419539759931559834633294114922235349401325219795930833205606821182455314258392464211546999627122475361433564960977197677630154700477101245978513509937284227600502245848812694154369701187258161767892453461738929909119817876125682755868062731551940306021286645342430107418277310160171400741140926542291803317742338473775166331200608656610352021276372742601381057535736591323125183434411407399208134696178142878089287772929431047032531359300402048508206864785103135096109925566133493638303624107988376088590315683595998927480872254738045787934028115617615048397867878611046650478584778773942265544272369226542075365526848647704480481738124509225029648397591114284889878415687482282810920905946878311734342965798492364203721764402236763620476220060485228708978274321022574964569517884814611064230290868848037920158508281961825529854458235323315520726302868560637186691211373803849910139520737242864864900981608182644063219254288065441627735151446229252329877917423554361732283822051491575352489025550683669818443379052232394029163469679342264871669974659001728001488228127732660655110630569459338006808732924945866788573561485879770268799012826404650501826531887371586137007470028794837828928234033393461055921634075878545029970882312774108741397887064523386882272413624490039256732886949819540730002995757701549368790549518743701302036483843986217826099402115150627361365452909736279114550573861184680517661486615956931212585093075531733615035562278627390578784000204975998792095457150615765440437713327204340412920020044248535887175084791407122438212705075238197067127471610596763065943293242480666101274809565923153571920806058447667076967380471398681344593822519078525823480406831662512327584071263923458242388515589328924523861523083812246844800834946302295961810017513784372955206055210897397085838479931579207599117198741568237491314893706483764212904007883519774571111073955317811534031972532717324570454238504620787540954055706245182080162581588132880456858185373982641903171328176784930528515971234707785651362936516316189306720545563675312005177370931476520042543345036591782197134815488230557902100332757970565100536046525120953247458727720612645596926594287262097692269514252178272142182884798167877769522879786389040565412809406889728085987673714783606540309179347419580277419449238421978033128472627675521817872167551767996273280008991361754512193275924133812569323884687972693962066282197193133537590738770345494941606763544898510054363874011638967826206225378775176173963075279913349085114156515759659252179956171346110673879737086702233739162746825009267378702394258665565064556868618429563069651442216567422975593415805644406206016641693087865340211771171206960132571417141247088711928941532849301813279747840713700993069749160016094909722400276987015240912395548230224992596759509443558113127244633263240428529985536775610820295299552683805939575078554263825845191912423367370128023430133987192688271754141522489014543276457562082354542542546878640248195343648316996131136527860525528953585262551924709679787759997667019969815243969339313316901026678468496767387102257309766542981789536616056518)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [122296565148254540291,127161046494980149765,128386126751916298778,8451413137669663191098036765,1041729071504341245628962,121503834854666342948,126764681347112178213,123918058929422537255,8451413137669733559842214441,1870148244028,70581075010332608579074835452483,15623750214062662,120674974606304744015,69235813991036703948119510979156,319266656012840417694990799296415335179576429826943303745020990050,4736615763168766612058005986942802563684,120540926565,65443336313468968690506807743079,69235818830280045900932190638702,147387617914,121900248380509000317,46710264447,1038482426519775446143643,1798197318304,1845984662231,1038482372476579113145048,1845986104026,1857798705886,244597423456874819511891398246761239268,1031694024579704590013159,4480888184989350115097029256692759630569,36843219267795362675362925625846749343093497,7932994252207748413214790400,8451637450077511537241461508,14836409692427013,90882677954498416578978137637264352760433819954057213274724169230160648,536106582017585072607550689106826002,961890536075294134080279,25151445798269497118827035401327385,4480843395605646282417735077889868665626,4511412394164706438198726133529022927651,128386078372599272232,4511412394243934600712990471122566878002,8156659550091542019687158604,550547261485547498058423017731625807,14735224557114214,147385455464,4511417586620021298054883339212440048503,4337971620718603565688125330296,4393114347883841830673977110603407397759,274454940333379726998606726,37971137029051781328765050830295943,148459983755,333656836336446390633125414734377620364,123918058931033346958,303467979844908465599124371,69235813991036703948121926898580,300704614933998275803543207192390011346837672853,8451637449356935600889205654,36347989608005851935651821093950359,36347989618887069809970804823987097,24015403004543931401038843736167322,25962752096817538778953089885311900,36348613544294089912409603643020189,38620193939783666787487944146785183,25962742118342495460176383590798240,321692972949234104031969997296585806753,3644650234838908665829292250018,3644650234838872628229737812899,3644650234838908665822849799076,4991683760158784831759117456293,4991683760158820886948710454182,3723878398533908756920509666215,4516266421989107470946063881128,327010534009101211001715308070612407209,4575714140242945341170752361386,4912455596463820795857493037995,4912455596463820787054957564844,4912455596463820795857494086573,539681574587675593746699774391849902,1762224018351,1774036620208,1810011362225,1810548298674,1834173502387,1894310384564,44785719597174923942692205560665013,44461201043516497215909049540088758,44947978874004137306083783570953143,44461557650050641426996599906440120,38803181887362579871762539768573828396356537,578212002633638396551788109022761914,38803245693227757678421519636638503999542203,146312958908,5397653126802873961831221793726,44217812128272677170821682524656576,44217990394058842542234905365320642,44218069622222537542325996582736836,44218049870799285927118155486925766,44218168734806821381909232891007944,528804429274476887153904025895801803,7883151592712914041070687182,147387552719,5437267208060006130627993768913,44867086978116139380684467528078291,547221897164575450549104420306555860,125539552712201343958,126332283006326477783,69235813992955435547764557419482,37197079028237595212172121051657697446958044,37197081686693586786839570137730334706471902,123125328637445149664,127989809983096886241,8615846824533484254498001890,118693294010553799651,119053577582696928229,123125280256248845287,2480176932285129739052864709751889179009251134247914,37436641802233923252451510404398618157093868,37436645789917910614452684033507574046364654,37676208563914238654732073386248494756500464,124710789224084607985,125539504332078912499,4586521565243464228630873813984763253750,125503519518209741815,125539552713275216888,4601143073207005451210001295472451392507,4586521565253371375722615702271308927998,125539548465843442687]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 676713581584722415993031255095535650209570117705581688305912829466821423175005442532741562204116937393386863530457206258954301672700537599453745804361117360671214726107436529202185153341125012405808462995940647867911780086689382272148196791701316126310088030390656566848554807931851424628458970388582219480673756293378779884594402282532158988531103403399356860046547331595925184610216011912246837409245246095350379404334762742076528240099773679132000946815176213259132679748264397081414075206798154360853968906901641922458611883993207108338124466025207346364067744308814140816132227702241599922669428412362882874582288947589360807019623873325189749933513482392876289292030761961992243992600380361555765571692459597500665412054757088980045043881891150302731070815717183479983781177505880290548219022507696204068609495392470309438659818920451118480652477220548942838982052749794489591066353772112817125124418973937364898912164554088418419277626192069901755416971872258574147160048556302179701318296063457499871178176572044968739659304409500888196222239822817548059850149854817272054109767710411911142544094100354850980334737259578318993172643848960853568269421412791267536757091341545821669727938053664795175626356668571617670709627939086804818481491416033823471534199440489812773282992345566363098521910841543454828032759191713464164118618316386902865423042094512151735522734230860767010425780024752660216460747278455578428524177203136017572062763160596561522141197948107263144473127423197943255777830891923262231985245004050930632417962820868705842912505710705730369446653552144276247305699717743194923655288887516098204933377728436096360026654481953573510665286909719676387233900562657977256727386857793963782171431786583952875727325523178082423192673052849598566987704060510277383848838894711354733935094382896393366325034944914751594415132811492451761928115762691518620582648656746173521377257984157883518797129628770557884122689288221001332530591296064006874672308636717333133615042010241488411062127346749219296261779378795782065622637320485306121133145445635306519073095801310504557742434719236639850204058083321055065198380824783007946298478411282233797129337371806007480719374756323556585542005180549013488765588229649217179384026223520123164052440937785137141166510650819090675267341614535997142177107442012502776239719978023361770364303632400057916170328537205602754031229401036434253854593003324769260343709207914609832714881458037135423459112992577705591357616509494121694389364718546834014032372425494418409068262966439471188710474594712977160172613943857072396537000486121346323347988323458959514207314876156864709529035113886346434275543857367489087449917471919573523322877832187806458084726604060761995972813341907522628468654999110239590901165918666753982774940728768298707487600872068441964868543031757078869838587221448019158660083189967712100021898890257604054876288795368953463545167719204087033174921931424611795748478530255117724097165409905164833627749411952273138449182554648264396846703858948494314172165520292913216059047383075769696561625811163986725521316690954864398198785050783343350613709588765752808936227516521677307918011958396995046559528944865593189601366342269631462681475583432523146256931144502107192229480134465339782961630918653961105911321090971746385074943196141129829747364678049104435227827836938623410981523564446186520394567753211035972897052727602209579975644509328966465990542216794782681871608144839822969171488160549135710101420280931271812664908434952962892783170407888096853641150)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [127989761602974454786,119053577583770801158,119089610778836276232,120710959421247788041,536106255205041478798066194369844234,7991968198422224904444122124,120711007801370219538,543652193074331871110774166021542932,300704261058283203161147787499281621029878862870,2967424424514961720574726897470906058249241,34401264526975211570229864595395611,34401264526975211570229864594412573,281815159004980933183323050757121479711,36348613544294975410179333151953957,25962752021863695186934120842269737,25962752021862809743218582783792171,1611646414137130074417645222943598145803309,3005544026357473576047363135114132470993967,3010985885609848797614699641591396532917298,212681753306747125441132805437084668983,4757443903971652270412137347760225573182325500667321226297,4393111670605774157655528286333517796427,34400878286055439148925267734697039,2447661063330048512720323292452462393105862191322198,64551319513147405644548123235425,4393631044447306821267556670860109386850,69909253375505328485190044750962,8533844406189608695457748084,92122550828898365422658803624635074373797439013648582044800941717296257,69691375927705657841269740213379,20320002275466990776555134872775412250170699697887483016,536106185847752378657008034137609365,308643680266547806699743571594775455105055560862,567164715056655078543100153860986017,961889959614541830657186,4601143073207005451210001302069521159331,4601143073197098295116248308012542858404,69909257002875334939249959605414,8615847119681389467405227175,300738741180653972043279191145141481561777083565,29856974733472189069246165476152496,4599141441807233157337508862117818766516,36711272118320581805234073710489597997323449,118693197253530555578,8534839054684247048303482046,536169211880042858739597264923694273,536331471165347983835383558224057539,36711272116292271491197582010808023988147401,2512330993939240245216997204465560927536262735303882,35988370805846138451123387977271426370606283,308732605535057892321870739694950686638441862354,3644632099475280368362979759315,281815159470450015470008697354968143060,297767842768886324823196557418796848341,8425041082045989695397926102,44217574414771062262949809348252888,281815159004983351772886099363722728665,8424816769656296485252338906,8478009210553350222332925149,11502127278923063202962285639276234114204903744109574971476192367845,93308788482254464936974699410827204013750127177726994831150243771421932,4601143073197098299838614790882188072173,529029348126754341461529853692056814,64571188210913269085731784070384,1041729107541934894617845,69909257002875335211928843457784,4393116944428444566562490899255569519885,8507248038050141200851735828,124710595710038119707,567245862637950685594807562069447977,2604038616028083490615220837671239796783415021835566,68560266232999867395110442210621,1309861528508219086068148667361172430591811966445522305532663111,38067225435891838160488710591369944214869321,11390232969025134389494377149878039137963690709601948202747354518867,308768000409546273543840592496211931698878584161,69909260629505039838295317288292,36348613544293647100473243922863461,4736716538915394298952778425544968344940,38803245692984348953718776105847593370555762,180786690887057399443871356862830351731,570911811031785120832488057880515958,570911811031784087796805531636143481,20718713073371138857183455071930092940692927641678878094,174754142185850474340812668655243691056096650419324846478741,93319105800649903728952798746477627683792147801323395272290289204696489,2529427404773690151429515535702069771863512410330552,1481004571746754409203565823556075124921829,20718713073549544818771700057067214390152573050425546219,68632568481778614282774694289147054934343574175037143777447141829778399399121687009663613140656559597,4736718648513749867438674265843366761967,1309861528508219086202083812299788425382603185022880195679458801,571981259554735349193918442512004471513703639327590695210118896277370264048845004679093632628821553654322768064243083725870591]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 286412625836529687970045229645125774748871943808857350476218948946406090266698449324053285403254849581791220593439553414466135456838384185764519750734008841776467046383574931517868052912657566769141265764990669451459733036446772745187142892647656222134872650518799914338209831622789627072496130696032094973342729799072292957449603984590567378356920931707568645318944790466303537348240341530210735496941132722896237051290710794613170365868357946868513703110383776619246436602875018248544017255403271789617748829350051577864962358770793799812393376130103970531882123508080333843140095144028435835431426922803473474488943261465556239581637292947347056085657606283184951032899920036206020891384953933187161407303289447607943760387579218047991815803198380989501611675152417737530259636354601198076069814344248543662398804516556407968449931365944550254882264643136897018904709759689482048481571184209545706857026772018967514668908423258111154196223837772734093682602635152802540726788539603561377671941683900262827848462138752467084246917529684624326722551217554141816158570253432715203545042362406006859399775937854518983861723541668003109540389738836590432818381322716969860114471677384700036739217234891919818114187604636279213732678583602334133754955023561357495641171935184038780579015581832697185848698890675080565530988849635569542651534931701241161714070831198605037359132466847260957090833342923458997554847959359397185468466751205410178334694982268187827093981587386418589612058695833516516456960493587412977333561796708437439063153924040592309328537029057713978985700855300093503747862495218190408079224799597319985618076742763870287483939656756227328372865851861063546462517641040431214729114646987706341101466879583919199540935705629898014057339288617483879872377716297036700090486582442013513482080328537437209667573501495131079733791212069811837380798684553472598411820848922898968811529307226066667149788163074321994911255787852322747564926795433673435255299224079267405983785138761264014101565821027617604360201520074470168710582487694760852517093078697399402709086657074849342279149593415254319515016375606838263225889353784680219799219306541675457775352924643798424319325938256851022807714662136186665875420047511661996781525701136273577640276289455609893476021416749594778202687378302599932488753679060258268284509530150251601037227323179155107084555488794456370371974261541943941796506011291628544647379538323942693316386001872561469896940956208116937007494286411244770424524722494335508670052969974115964453622211891916601783373456630191610538512352771764757810640406092538456937767056636597541504346146317276690155063525524028120336690482853139117017966749510082054787309111311452028158112264121031423359581248787315077727266251151067072097328435802913104395800432427745381354081338529469279293782572376363788194805406513196162929012721143088390511421503878422678730662307022610036638131402198982027866056860086262210327742935192378353058944600516460461911754103339966820801116326713345676109035620645202090289435082717009004753666330052959822644488808007833123374291723494159989640289308917069414863073328917952745476118042396232984783292556937283899126506467054929689209108051212904100045503130137195732432905663906091690556954644353)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [562238001002730408203822443903963739611178852093715321826905478503936058939125208966040277397967741228610,413067246247676306923424524637801433701554950075478109163628893768,7879799745257247265131697756,4757443903971652270412137185491040387655928432997861267045,362234994718233369408034506071582578281,4480842665448804071271954917781076547179,2989166602622789061416753136537548988520056,34400957528725801172453352184944261,536331471165347834514038716812334728,64551335232726871148100455601803,2415138681991098910241917104952127580282267409422009,281815159094112616011870430549858424510,7879800040531506121725286101,7879800040531506121725286105,180786690877151461130339104018592569055,3169205088866370713557492831968,70525527829329400624911123579345388131794134243052,127005341597067202757368524397455860610648038636786682402574446019217947774617433392915001983391575230107457373,65442659315009984498168972285791,8615837084598515163938789216,37212286064288032692953225855205248040277859,4511928622212394905542885114155842508645,127019384803162509969996476412076185021426583506725818600072132036402317339074981280134497407974303645231585151,4601143073355558255924246935057416066976,36348613619248818948144110744541092,29856945022911246220119567628670886,8151539913789796376506341289,163707095806940261822754400739025303527345354151851,528966688551307135570590763212445613,2931567749430542671314674816944,297767842154857184857697456816582465457,572760915008339202055508137424525247,572763808951891156921604470799701954,21238955110708687362268811319626163099682596947333598243950757597395602151750475067767088042125475458767502488668830898952135,1060869473037234961423138537211057163975738158789844431670418374177052211601848691017621987662084689518486643382216,45036969968687495232801860457156584854828915035545073810446222968807585088137193571654302641063959935087818371565751336277961,45780657933576524906622765178693452274635870303879890182141452863491291603278043835707640502808639630541358485093902614370250,45037000260215130383609215142870410442289603259205228317986381283506658957189425984977896444849184136919297018153514725119947,45284896248511473608216183383382699582225255015316833775218124581734561128903042739662342398764077368737143722662898484484044,45615393941378962756884786351685259514678769133138819877320290664672690155468965999251343200198710809329460682087646774794189,1057562725076209914753914540109662892880056309204738226297944169562027174649092271481995967687721380546164589434830,8497326629963096545352218847041238741784240788641469207740388907514579123225340445337731330140989544597929240006072271,15456547098337508635670341894434596701686891832032258802674462370442393710095009608394744395426837286721491,8523184196511125710892253831467908574798994080159592861076128349288038653398431989982158313353237068426578310971103188,11502127278947592121678086492726543267055635937083399455986184984533,119647798036971053348114545277489874594295529044785486627999359331820143070178644434059027130407723944953092054,8664553383749383722327065824621567143759187791839903526584762416845555060967168201620562555179302830156849594545313751,121280769051555984264388412766018261393061967806070799538565524732259023738566667708174989013267643593178322913,29856974723800044570451415052883938,4605853704214367504005713460520561027933746105322934886679532314365977974710951600083286947760022306483705830,34401264547526950503678560564975591,113150175245762222344197110598491845463120586819444623792001637702653093650574131330023092960040429373789711360017594667252964329500142740518745868965877,70526136095469790236079115738479480752683046033672038393292421657319789080304216891950702214693914864137556131495899404283,174235018369178188242944373900144257486403410161412706113535]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 214726111441978049966141297619944848327533841179308669526156272736650540721598789056403429230080620096123047718610665172886470765614808759172447167761989786357804549919217540891229509140569994289705914358984536141688457475046182686344003799347224794583443930200078901636236422307320430778500971509145740564859668234579870926876339861401599200869706364488809367155351868293819189752189971309874719927952018396547525527106169302446512397000546413572788850749676387114477762166128487603447017170203953250076073950300781548645436662746915848162042490934536664233014208345197610981927316402408223705920903049660500124533439616629538140997737563273549716252000526417275513069376313726032642038965829089458395583956292302097727278800013749366407629343037521741597984669602073155396091482002193454598982429644416884533991280365995903853673569005422928931072746746205029721990580300693606515173238297150473946472846437258150294943302840568576976349829484799830006071463970010426295472462900332803493020589427022159499512824448336754565897821041675687922472891631684662896371558297564586800434919916467878070552104818838609618626729889801821665433845892798646661466678369183346281700885865428454302341213921902368963854131793752779496599701812476030599073801099964079200201477494990722286719779396069438252135148742806284717836209245141627512520634860163738047134121565536692959493649551060429388055506239607673982798157235402286729363474224651315849823743789742885685464246870155541296122127066946439520171334252778530617570975603503379786151521753114502852726416196253071158629846011211625589712335722188132211506629555394001428493758660607679077755277437665581258697101559833019568412106806980741113758520775267577804171762594213161567239661543506257557612282502124929508098773217815741065339615489090813892515400050702228410993973311191584682177630527181578693472908171294673692713424328740844717933697636158121895828141309409628606369602972958933014735760147235808575956837723352963155810113978222847082795078778847442462301284945061180385200154092875991819067604548229159116195981723290312978293252574477144309402521064422081738941096209842589647217508591678503480132067599790466491339073417325457549067939172053907700032510674387930124292167629428302416227827902201171625998940855830725203564236401110069957092488096028444950661410741914336608600803202114268084138157132080968497320332490129026163631793410854653768882308028995855822854666545015041150678051306936243635783843475205875496623061752315271264728002906550653844796945087139703323338196934893046165813135945953977738292566179147317160457159093897928260573148432104054651477743005802525525325011815630934782993719689374446586939118205940331311836721519766483180095568067127995087603867231471424712948713189028291059583869868545546628088301212151248228710844304978065384386393695618645949675815602902685346021508514646719324477312472360002504743545433527461430687396147526219083554678819602975779074548812143077612239341834259989637717883909644774153970646589701966698266834886367625051200484821893791733092992232672905311224936789242804838961444286772313024860567979635782837970808160995904658246894278092941664902531660321722236342738147764865073208)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [4199373111055454801342875605052,4437086614293658086721343985770,126764632968600557681,64551319513147819960320678533240,70971833087706938807600523421902754738221625071477445362147886673405465091865091047743312707830890859081024978214669359271,4605855944779996236218926347964737855623363681220420376075826949519295994306074842424135806558663880143378616,35498362203394505451645706585671524855945407,4762839094584240812177581863915662108799170739395877753170744702467118068010231521241347866362967365965337801535740013816987097280,8579824580436797486202928087250914433188626492739127569629461701951870630990668515019762843844545619657907267166116046,8415808078533438024871710147724349571599943398289897412900153787396426012638680749990766626405030277772484046277941457,127849349087751549073634840799090134780485976737013611238178203522564305831009931632576396536666723019806316755,37731171899637729167105444642527132513266595276557683720813177364715247150904384306366843355238872264022276806868,20742921026022844156381681140571826351797903722483003539581708941940144299314792685346572183572376237041351335125910615595222,40242836246231619887554211526121690,170161873816160959698550340277606062306,4333296167406553421493370907635430299894,8497326630330056323910630288898970085032574699169040938935370359282511946915034431476106617660890083202395783143987456,70971833088759251016583551993146078024687709810001488496738034091723240553507956549441735661408809051693225286222408161546,4437086614293694133112160033044,2532120709827282762493620232574944541901414312994596066353713173751453305636077294536988194431915024345089254889787332886,2542211320508136981170388894441511559953204214805646118592020162541846594102878197205501602216959529478093075164604504345,2562386379444690082239316579459829348890600816446622846485130569338055393039915752435724435065024838333021222052743452957,68034393827318213474922003806302610877896074988689881143939526370624854003334392679314211329535557925942793990601021954334,570228325450970323415830034009828755901759895745880552050033666214120328788909159388215105867085851560509290468903314463496483,5476889756373298713031999691057,4722653366777495269352516043917138958655,309093609840018211844383060125881706004812657124890935628184204203787725556189078901775195415317240582769992137808192,8581055893497394592236723249111775264368369145118780013104760482766534105679466004025361933452520528939109867623389518,8581055893350610680813358672368682727069035580907799853797990294687899189124929070087279430496463838341454184182815065,70296009876374160179587237780282742101251784774480791575600156876529707220913609055323359699718824161059698287895619148124,8663553843824311621664067912578358418473421285005215549831352566263399998234264671149712558962957299379006597308193117,169926009045179137525251210820744137018285719162687950201712349093410865742886554219843307626187712476770948875307850926045370721,4605853704214367471413137839109493574599646156612813783928175547238090080979251565850153812347022981264939365,1057562725047092412218991635383373578864880091882464511340473976559208141410481155077248181297254606131736046836074,20742921026022843936187891945891618288364955952477461046669816477233863718313901953583151803047285477531523712081842275457389,20742921026022843936187891945891618288364955952477461046669816477233863706340549789749729645663597485503375073550614917126510,2532094851809429191429186028551222935591425287167106423346324998659493095591416229349739165527707654797281233509722200431,8664785156664732860562816209324580443704163591068519087274150606250556264443897576574617249244150974675823952102791537,169926009045179137525251210820744137018285719162658293856377737900971613231127554879598903468214733003714980039503210027914729842,2532094851809429191429186028551222935591425287167658819203183476161298938939020958453311398645823290892300156591398820211,1067908091873943698127867734227786112405290130637072113638712565305509932409766027246678162856403382958086212917620,68034391364692440885774863619257740241713702500038284533369070542250016366326587668350898750847033508956061127437933713781,8414828679471040890871102190178769943079191427034157616467504024114413625977660008191633088128775684337867870370371960,8469006437991083300334932050701965450034451314167088543981387954301201893585641956867672320460376333456012051315005817,5578372307873270870118460547713046346582977432473946460449444252938325393818326946149927384529509063494702547691114699132,5497676999183054976691713073587952225510174126448033225673486148046430155630300658817750967239504756262330573566966339966,1013791469146576943403926705618058890451466490798493712785457994881186134231668505446353516603450702260373987367295,1027200766536992296248836430228081029774967267890177752051970115884987371622304202225424518189920573884387154827648,20742921026022843936187891945891618288364955952477461046669816477234525765367022077325584290090748932569139601256827788040577,671103149185888398182252936747090438135395407769291770152245572544829839026024265203492106610103168314442026064124290,70981927391724977256069136042495008630307688610681677780461649037525239901138805245302069536547932612919519714134531873155,169926009045179137525251210820744137018285719162658293856377737900975630747892670535910625612444879651879713987826651365451602308,20742921026022843936187891945891618288364955952472936261764860583614649837902412289816381377436231502821621755311928037710213,2532094851809429191429186028551222935591425287167106409859769043836339860534876344714395854729355456805863487335466899846,36654863282286217622764160765582388123885907429383192849109390891155686372012184008534052733932766898416571897576725950382580254742919,70981927391724830472157712677918265537770389277117466800302342267533320695453084482237999873520216131732120666090592377224,309093609840018211844383060125881706004812657124917912033512881955186822957657034417282390451074138292844568080652681,2592645885283025594549388132467293951292492264261173135222555373105996252604750885737190484479290780516984727000087370122,309093609840018211844383060125881706004812657124944871980179787383721232508637759520419809857576439253581567602301323,8139014636096279536384514755727434499280973683663078018134101135500089918949027440864994809331770864222099695487523213,8304010537043681418085933236146786064229783267515736545687548346795166007814025011969957533912097982269012884888590735,2532094851809429218308310686104954795489839308701490033426079829689584182383558743668416629008843766590630575883598010768,8304952660038204765806182285606663417415858125089634830643991153496802541986156233634444874637150901037332745571899793,557272713785031378345656033857921556550617900340167891423404636691637603765062830700668308221893035436855895435899196630210963,2532094851809429191429186028551222935591425287167106423346324998659493095591416229349739165527707654797281233509722200470,5568285393234736664657420097691621727881348895843619583224571540833020073899156908497796945273129991438135679835606981016,37901415089960713420134996573747309095135220423118973570522301817886435117557299059616040253371990456523267170475421557129510171810201,4474470615513454299653828218454881262642421438255304909559892134108733874604401082736811898012589183336016009147073807888471398810,20742921026022843936187891945891618288364955952477461046804624439499308091392519704939754878629619615148396347245661203306907,8304952660038204765806182285606663417438092016137161522522764399508847943821138721469064724894896982987204515590150556,281815889637195746930143955056894089629,559090617699204561992798440334593231525660744083275682567601856094940926339668320752894322461221354650715287907200464792426912,1017096602480096843578450920280427984316805131045604252693502749306560556145325107841445523500115067065759617358243,8139956909397528181630090390114070229124656468606784810575943513062948198259349393734862410598237563027204765485472167,24760300987517868722688151063727844802098649812371267123578574223396781720001310565783115933173143853334235252667730267778876893409941929,1631450905145583460466335747792143413221140150303037867,37731538859416287578547302373870380847177122726955950646209823145511130589105558298760630864994539691415609383340,121244073073700143120195676620620124390991869568208961601813947665129967947875095385334743103709561042528999853,122858696099357153464369694530912793597312651320583431512925210208058361652641388690216036165099089525863455150,3066941624555634988324140557969401108940842484680921899851691956543045369705819152915420742531689216666472104424444760563467769977263,8304010537043681418085933236146786064229783267515736545687548346795166007814025011969957424969747304830731849136445872,119647798036971053348114545277489871880197460335747837939692585832916669626117509958918010190744913564686981559,20398303738473507737814751104330474937751737273654755957657315673737317349257920262165112421800828322692355562276464557204251413548472767,123702703590041499780642476620383961591525787236597358966460642900952749271041951099585802992643615778515556808,2356942552601637430543448833310966502173729490351401457129314314443961151129637704761306415607275388475010758391740744078005828164056,20742921026022843936187891945891618288364955952472935709571228007307697499422053926815025654935784240421455544778125572413913,202828481263156116992301020264668848942688232284714221049698554404940809093765989036627869374321442807432145632098998823001838068668951534044,173312598803576951567807274910958068008817602333653238284155648089692033392134456835241489889982514053608320621471859959981513182,20742921026022843936187891945891618288364955952476556421215312503133145237338584179609335283368667999661657882335877487761887,546200026307794714313211452448105622881154960724524524540350926864521278012989851548816430541364068066942872438512101919660512,15407272714009596943038078164262090927568215631093096512906662610221190288929046067596365090574861930174945,15308723945353773557773550703917079379330863229214771933371063089778783446597118985999606480870911217080802,4605853704214367446964726747958089500737378852440281498019920115114199723495354542344700689602472140043557347,309096766336338227843459501046746159900074989379223147693750969299715516436966285066297493600859773921904429080091109,37731153544924098125535045498162117312273510453650868989255041115458827794098112644700845002581343591929068231147,169926009045179139329078727420520200797807595997078302805512110868853183148010360967633718643834616569780073472950232596762171896,168444731376921401613490431821249678606440505946047476707262853139421598875330413742403529351285948636224157952645871307249283677777717029209022503423]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 151267819153735663582217292625084735764251620468138596227546419749183442543725358771504827571362026285054420967733660770355336858216120250575237526373689568616947297555951916105165921539111324559248106578105776001366975008602806971581909397203962088591682119427090856775923581261708775386471744830640378345581120105935341458051642889062586449236668259971536139586085578805621056069312674119105560600299587705093806972003971335098203338981314818288840041551221068096992624946878002648808821217097094089830658716072758356289679645994598393052563094169730966950821858695054813069657868377141395802736058848255708420275981791354553523003444650777338077421700599363130741230051815019060205175806027224658671381169494000145252794984374256815163097877639672882324357444383562774473088126268346086610217622937981854834029224981553924410148854133930808717877111453941713848164779586554918272781344652190408508792696099500193951047127027630707192673173091201290566591766700835605287941264792157941635326149025365418718287394320489483280089084463430902338256025470980864942010824062430687033233866709771379889159028308958350781765903217279277801189267342287335321863581451900308266797731168313612760859675677436347379094875986183030425940932419634768667827740799948454089549290015622374616213684961656392102649440433256991465524845225680211452474105695078971401197548988773764855321219553579825860705646046011307705320095209456736668600726457995185995172895282153253637330976181455138354713883429990437043997231002182534036887115113755229344988040249187806021085970632778834873456427079292093981600297057167501752610635668205536397602536497401255635392656716224184678339905308373575873754065840460570949364968359160398245697153969517605847367248972794442537861891804500891280634379395354331380901685133496162055992484159123983011455689055160005461311849039078511094262872591999792596229976334896064272164968429041247238473658483683864688422565247192274684040306966727058182301597676165362122465458485134720650573415519476204531652370900277923390738643552713028033201579812338106889622835385603449381091118030670942463602673477354538432737480609759469461468546489464021710679014195284283587233083864147772827550411853499788754608442520099884036439968910460608401438248082563382302394322262373491657307193542634923903812901929395490104657272864987802240767683737837599418591798253171577439379915260589223314276809186580438495404044372751763304924158934019308868346330868217180663040523808330292726453294319587301747137471457213371322515800735506907966752709806429943651203960135320318086378508033349739728881368478858359941272579671684011740415914629057266581190778598384865609925262629121359072515047769038583799667387744869743775145731872430103767575525443108363646693634454039014904294552405926188761392197754593706582654633769761500287894499614921846581192899332624546974636330382110420628811037153189741085490780691347065720539636619248217615551452738857721038962509912031470437584367460693715432333073091967060556531115184790088388714063654337858679414084411034587415801119908250090659591140700375935395837030231730521257840040862109770712329517750584430341198134194647433776244967437089626483802767197158048293308748583230329109375906320465165033612521073782183291465227448904420490092635634283318534146764008195911487820751231658606162700169629349813314148588599805182483074794573415616471794923669582237785406581416635802603043281656631364216946654069155829853660982540485705627847114394969760769419434765686060372772299440875847341754237980283642751183939264432330184)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [562238001002730401240811370600352722257980816948276550051259779677026333434491521282312095876748505357264]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 465 s5 6656 (Replay.Compact.unpack 465 6656 12337753353088381643181296029576899099373517466333335488411694040359591280401061531980892870467663040310402624996122457062098825269367216127034184452341997927823184739471301208567276811737056613164988312731303688382979529629321681254174258167550625626821341432786219133832957630952893311758272190841285184713840306170334833437643796122324366465018494351512933484050031846387348899761522436988005370423824262508475086621339790269983294570826752245570947887303328769784428408651248513151502273808879418151529074936262687806255713172609719514944770418524085428201873710465545754949647603060555295116960497525040127859679010616449177869907463499516125492565781150288970878328376936353916672385430021618146978283745146668335741023750019468300288327198817975115668375324626929403068540218640017283431748978990333815535358378440168212041813468942282147201850392587750245422522179871686391297807786531117726604073258684314728022438246013867581869883071916438043082280851056663584035608955838541530125740219031121273031538659772957658960838429824911661964526409804054170515488794683242448269105653199620686067921389676670450470052221378202492616732801141867047679146716103169666806281487095298103586468350535867641150695890444397356281171242477074187589730419854729723606511633328633260131635258517046821929722540336750571520074123517112119857119680228854355351461309715394712462480740546923964042040333528493768642172506856625995313424451211784890252933826337431543137219812037358406401881440232097268613191066539329568896741371815365384347609468672349673468084659405105958232912431110009770419213480890173201752641425268489478260713908604612869319830624911701140093406774836641295915234011104282130344757779297262771682512586626119970009590791696817657796420380872841998050503750395239609671911394287805805123894939571465331331864179897228854779667330740805709581146428530314508658153937064095143286282331916108133761646160501547150669554520373621053026293099393471927395445080032727436734385288008795377405623955150376046604274550546361081154514683632781979707921202724401462959565967480998579291779951390292461376151016586340786269331887056192757539114610205808413388349332452370564376640433237760324070474447073079672539983111246976141600371009047164751044505141173941374847087774549557602960014474106224048202889774136694405386608976442792645419677116028381771952467015565807903097336776873935984925922672358616635519067806576283545383916786368608695575023225666516020503360451243941163912229622613244915343380936781374854967524651516838504525820948563045994872459300586298093063064710953080964547013236659141551652937347908001249236267682107341771319577094157907100750324314153522223741133089957474153269064)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503031305676822354136542590801609772070683198807466843503348254645420680 := by
  have h := step5 (step4 (step3 (step2 (step1 (step0 (init c)))))) 7120
  rw [show get s6 7120 = 3618503031305676822354136542590801609772070683198807466843503348254645420680 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503031305676822354136542590801609772070683198807466843503348254645420680)
    (b1 : f 1 = true)
    (b3 : f 3 = true)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b15 : f 15 = false)
    (b22 : f 22 = true)
    (b23 : f 23 = true)
    (b26 : f 26 = true)
    (b29 : f 29 = false)
    (b48 : f 48 = false)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b70 : f 70 = false)
    (b72 : f 72 = false)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b80 : f 80 = false)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b102 : f 102 = false)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503031305676822354136542590801609772070683198807466843503348254645420680 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503031305676822354136542590801609772070683198807466843503348254645420680 : Nat).testBit z.val → z.val=3 ∨ z.val=7 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=30 ∨ z.val=45 ∨ z.val=47 ∨ z.val=53 ∨ z.val=58 ∨ z.val=96 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=140 ∨ z.val=144 ∨ z.val=153 ∨ z.val=155 ∨ z.val=160 ∨ z.val=173 ∨ z.val=181 ∨ z.val=204 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b3,b4,b12,b13,b15,b22,b23,b26,b29,b48,b49,b51,b61,b65,b70,b72,b76,b77,b80,b86,b90,b102,b112,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have b15 : plus l z d 15 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j13.mp (eq.mp a))
  have b22 : plus l z d 22 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 21 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 21 0) (portPin (p:=z) (d:=d) (t:=l) hp 21 0 ins (by decide))
  have b23 : plus l z d 23 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j12.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => j10.mp (eq.mp a))
  have b48 : plus l z d 48 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 48 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j11.mp (eq.mp a))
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
  have b70 : plus l z d 70 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 70 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 5 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j6.mp (eq.mp a))
  have b72 : plus l z d 72 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 72 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 7 1) = true ↔ _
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
  have b112 : plus l z d 112 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 112 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j8.mp (eq.mp a))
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
  exact block27 (plus l z d) result b1 b3 b4 b12 b13 b15 b22 b23 b26 b29 b48 b49 b51 b61 b65 b70 b72 b76 b77 b80 b86 b90 b102 b112 b113 b125
